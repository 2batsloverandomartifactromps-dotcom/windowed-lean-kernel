"""Build a real .olean diamond and verify it through the resident module checker."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import shutil
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile

PROJECT = Path(__file__).resolve().parent
CHECKER = Path(os.environ.get("WINDOW_TEST_GRAPH", PROJECT / ".lake/build/bin/window-graph"))
MODULES = ["Base", "Left", "Right", "Join"]
ALL = {f"Diamond.{m}" for m in MODULES}


def compile_module(root, module):
    source = root / "Diamond" / f"{module}.lean"
    env = {**os.environ, "LEAN_PATH": str(root)}
    subprocess.run(["lean", f"--root={root}", "-o", source.with_suffix(".olean"), source],
                   env=env, check=True, timeout=30)


@contextmanager
def worker(extra_env=None):
    with TemporaryFile() as log:
        env = {**os.environ, **(extra_env or {})}
        p = subprocess.Popen([CHECKER, "--worker"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=log, text=True, env=env)
        try:
            def send(search_path, mode="auto"):
                request = {"searchPath": list(map(str, search_path)), "root": "Diamond.Join",
                           "mode": mode}
                p.stdin.write(json.dumps(request) + "\n")
                p.stdin.flush()
                if not select.select([p.stdout], [], [], 30)[0]:
                    raise AssertionError("module checker did not reply")
                line = p.stdout.readline()
                if not line:
                    log.seek(0)
                    raise AssertionError(f"module checker exited early: {log.read().decode()}")
                return json.loads(line)

            yield send
            p.stdin.close()
            assert p.wait(timeout=5) == 0, p.returncode
        finally:
            if p.poll() is None:
                p.kill()
            p.wait()
            p.stdin.close()
            p.stdout.close()


def verify(reply, checked, reused):
    assert reply["ok"] is True and reply["root"] == "Diamond.Join", reply
    assert set(reply["checked"]) == checked and len(reply["checked"]) == len(checked), reply
    assert set(reply["reused"]) == reused and len(reply["reused"]) == len(reused), reply


def rejected(reply, message):
    assert reply["ok"] is False and message in reply["message"], reply


def main():
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        root = work / "input"
        shutil.copytree(PROJECT / "examples/module-diamond", root)
        for m in MODULES:
            compile_module(root, m)
        staging = work / "snapshots"
        staging.mkdir()
        with worker({"TMPDIR": str(staging)}) as send:
            verify(send([root]), ALL, set())
            assert not any(path.is_file() for path in staging.rglob("*"))
            verify(send([root]), set(), ALL)

            # Change a proof in one branch while keeping its theorem statement.
            left = root / "Diamond/Left.lean"
            left.write_text(left.read_text().replace("Diamond.base P p", "p"))
            compile_module(root, "Left")
            verify(send([root]), {"Diamond.Left", "Diamond.Join"}, {"Diamond.Base", "Diamond.Right"})
            verify(send([root]), set(), ALL)
            with worker() as fresh:
                verify(fresh([root], mode="full"), ALL, set())

            # A base change reaches both sides and then their common user.
            base = root / "Diamond/Base.lean"
            base.write_text(base.read_text().replace(":= p", ":= (fun q : P => q) p"))
            compile_module(root, "Base")
            verify(send([root]), ALL, set())
            verify(send([root]), set(), ALL)

            # Lean can emit a well-formed .olean declaring an axiom. Its
            # inherited name and type must not make the old theorem reusable.
            theorem = left.read_text()
            left.write_text(theorem.replace("public theorem", "public axiom").replace(" := p", ""))
            compile_module(root, "Left")
            rejected(send([root]), "non-standard axiom")
            with worker() as fresh:
                rejected(fresh([root], mode="full"), "non-standard axiom")
            left.write_text(theorem)
            compile_module(root, "Left")
            verify(send([root]), ALL, set())

            # An imported private file participates even with the public file unchanged.
            private = root / "Diamond/Left.olean.private"
            contents = private.read_bytes()
            before = private.stat()
            private.write_bytes(bytes([contents[0] ^ 1]) + contents[1:])
            os.utime(private, ns=(before.st_atime_ns, before.st_mtime_ns))
            assert private.stat().st_size == before.st_size
            assert private.stat().st_mtime_ns == before.st_mtime_ns
            rejected(send([root]), "Diamond.Left")
            private.write_bytes(contents)
            verify(send([root]), ALL, set())

            private.unlink()
            rejected(send([root]), "olean.private")
            private.write_bytes(contents)
            verify(send([root]), ALL, set())

            duplicate = work / "duplicate"
            shutil.copytree(root, duplicate)
            rejected(send([root, duplicate]), "more than one location")
            verify(send([root]), ALL, set())

            # Removing an import changes the closure. The old sibling must
            # disappear, and the unchanged remaining ancestors can be reused.
            join = root / "Diamond/Join.lean"
            join.write_text(join.read_text().replace("public import Diamond.Right\n", "")
                            .replace("Diamond.left P (Diamond.right P p)", "Diamond.left P p"))
            compile_module(root, "Join")
            smaller = ALL - {"Diamond.Right"}
            verify(send([root]), {"Diamond.Join"}, {"Diamond.Base", "Diamond.Left"})
            verify(send([root]), set(), smaller)
            verify(send([root], mode="full"), smaller, set())

            empty = work / "empty"
            empty.mkdir()
            verify(send([empty, root]), smaller, set())
            verify(send([empty, root]), set(), smaller)
        assert not list(staging.iterdir())
        with worker() as restarted:
            verify(restarted([root]), smaller, set())
        with worker({"WINDOW_GRAPH_SNAPSHOT_BYTES": "1"}) as limited:
            rejected(limited([root]), "module snapshot byte budget exceeded")
        with worker({"WINDOW_GRAPH_CACHE_WORDS": "1"}) as streamed:
            verify(streamed([root]), smaller, set())
            verify(streamed([root]), smaller, set())
    print("module graph verified fresh checks, sibling reuse, and invalidation")


if __name__ == "__main__":
    main()
