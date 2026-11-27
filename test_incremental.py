"""Differential tests for the window-check JSONL worker. Build retention first."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import select
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
import time

from native_checker import selected_checker

ROOT = Path(__file__).resolve().parent
CHECKER = Path(os.environ.get("WINDOW_TEST_CHECKER", selected_checker()))
PLANNER = ROOT / "retention"
HEADER = {"meta": {"format": {"version": "3.1.0"}}}
NAMES = ["prefixIdentity", "tailIdentity", "editedIdentity", "appendedIdentity"]


def binder(kind, index, domain, body):
    return {"ie": index, kind: {"name": 0, "type": domain, "body": body, "binderInfo": "default"}}


def theorem(name, value=6):
    return {"thm": {"name": name, "type": 4, "value": value, "levelParams": []}}


def encode(rows):
    return b"".join((json.dumps(row, separators=(",", ":")) + "\n").encode() for row in rows)


DECLARATIONS = [
    HEADER,
    *({"in": i, "str": {"pre": 0, "str": name}} for i, name in enumerate(NAMES, 1)),
    {"ie": 0, "sort": 0},
    {"ie": 1, "bvar": 0},
    {"ie": 2, "bvar": 1},
    binder("forallE", 3, 1, 2),
    binder("forallE", 4, 0, 3),
]
PREFIX = DECLARATIONS + [
    binder("lam", 5, 1, 1),
    binder("lam", 6, 0, 5),
    binder("lam", 7, 0, 5),
    theorem(1),
]
BASE = encode(PREFIX + [theorem(2)])
EDITED = encode(PREFIX + [theorem(3)])
APPENDED = EDITED + encode([theorem(4, 7)])


class Fixture:
    def __init__(self, root):
        root.mkdir()
        self.solution = root / "solution.ndjson"
        self.plan = root / "plan"
        self.challenge = root / "challenge.ndjson"
        self.install(BASE)
        self.claim(1)

    def install(self, contents):
        self.solution.write_bytes(contents)
        with self.solution.open("rb") as source:
            subprocess.run([PLANNER, self.plan, "1", str(len(PREFIX))], stdin=source,
                           stdout=subprocess.DEVNULL, check=True, timeout=30)

    def claim(self, *names, impossible=False):
        rows = list(DECLARATIONS)
        if impossible:
            rows.append(binder("forallE", 5, 0, 1))  # ∀ P : Prop, P
        rows.extend({"axiom": {"name": name, "type": 5 if impossible else 4,
                               "levelParams": [], "isUnsafe": False}} for name in names)
        self.challenge.write_bytes(encode(rows))

    def request(self, mode="auto", windows=None):
        req = {"challenge": str(self.challenge), "solution": str(self.solution),
               "plan": str(self.plan), "mode": mode}
        if windows is not None:
            req["windows"] = windows
        return req


@contextmanager
def worker():
    with TemporaryFile() as stderr:
        p = subprocess.Popen([CHECKER, "--worker"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=stderr)
        try:
            def send(fixture, **options):
                data = json.dumps(fixture.request(**options)).encode() + b"\n"
                p.stdin.write(data)
                p.stdin.flush()
                deadline = time.monotonic() + 30
                reply = bytearray()
                while not reply.endswith(b"\n"):
                    if not select.select([p.stdout], [], [], max(0, deadline - time.monotonic()))[0]:
                        raise AssertionError("window-check worker timed out")
                    chunk = os.read(p.stdout.fileno(), 4096)
                    if not chunk:
                        stderr.seek(0)
                        raise AssertionError(f"window-check worker exited early: {stderr.read().decode()}")
                    reply.extend(chunk)
                return json.loads(reply)

            yield send
            p.stdin.close()
            assert p.wait(timeout=5) == 0, p.returncode
        finally:
            if p.poll() is None:
                p.kill()
            p.wait()
            p.stdin.close()
            p.stdout.close()


def successful(reply, *, anchor, reuse=None, targets=None, challenge_reused=None):
    assert reply["ok"] is True, reply
    assert reply["anchorWindows"] == anchor, reply
    if reuse is not None:
        assert reply["reused"] == reuse, reply
    if targets is not None:
        assert reply["targets"] == [f"axiom {NAMES[n - 1]}" for n in targets], reply
    if challenge_reused is not None:
        assert reply["challengeReused"] is challenge_reused, reply
    return reply


def rejected(reply, message):
    assert reply["ok"] is False and message in reply["message"], reply
    assert "targets" not in reply and "count" not in reply, reply


def agrees_with_fresh(fixture, reply, *, windows=None):
    with worker() as fresh:
        actual = fresh(fixture, mode="full", windows=windows)
    successful(actual, anchor=reply["anchorWindows"], reuse=0, challenge_reused=False)
    for key in ("count", "challengeCount", "targets"):
        assert actual[key] == reply[key], (actual, reply)


def rejects_like_fresh(fixture, send, message, *, windows=None):
    rejected(send(fixture, windows=windows), message)
    with worker() as fresh:
        rejected(fresh(fixture, mode="full", windows=windows), message)


def test_challenge_refresh_and_restart(fixture):
    with worker() as send:
        start = successful(send(fixture), anchor=1, reuse=0, targets=[1], challenge_reused=False)
        count = start["count"]
        successful(send(fixture), anchor=1, reuse=count, targets=[1], challenge_reused=True)
        fixture.claim(1, 2)
        changed = successful(send(fixture), anchor=1, reuse=count, targets=[1, 2],
                             challenge_reused=False)
        assert changed["challengeCount"] == start["challengeCount"] + 1, changed
        agrees_with_fresh(fixture, changed)
        successful(send(fixture), anchor=1, reuse=count, targets=[1, 2], challenge_reused=True)
        original = fixture.challenge.read_bytes()
        reordered = original.replace(b'"pre":0,"str":"prefixIdentity"',
                                     b'"str":"prefixIdentity","pre":0', 1)
        assert reordered != original and len(reordered) == len(original)
        fixture.challenge.write_bytes(reordered)
        successful(send(fixture), anchor=1, reuse=count, targets=[1, 2], challenge_reused=False)
        fixture.challenge.write_bytes(reordered + b"?\n")
        rejects_like_fresh(fixture, send, "challenge at line")
        fixture.claim(1, 2)
        successful(send(fixture), anchor=1, reuse=0, targets=[1, 2], challenge_reused=False)
        fixture.claim(1, impossible=True)
        rejects_like_fresh(fixture, send, "not justified")
        fixture.claim(1)
        successful(send(fixture), anchor=1, reuse=0, targets=[1], challenge_reused=False)
        successful(send(fixture), anchor=1, reuse=count, challenge_reused=True)
        successful(send(fixture, mode="full"), anchor=1, reuse=0, challenge_reused=False)
        successful(send(fixture), anchor=1, reuse=count, challenge_reused=True)
    with worker() as restarted:
        successful(restarted(fixture), anchor=1, reuse=0, targets=[1], challenge_reused=False)


def test_challenge_receipt_requires_whole_solution_hit(fixture):
    with worker() as send:
        start = successful(send(fixture, windows=2), anchor=2, reuse=0, challenge_reused=False)
        count = start["count"]
        successful(send(fixture, windows=2), anchor=2, reuse=count, challenge_reused=True)
        # The appended window changes the solution bytes without adding a declaration.
        row = encode([{"ie": 8, "bvar": 0}])
        fixture.solution.write_bytes(BASE + row)
        sizes = fixture.plan / "sizes"
        sizes.write_bytes(sizes.read_bytes() + f"{len(row)}\n".encode())
        (fixture.plan / "2.plan").write_bytes(struct.pack("<I", 0))
        resumed = successful(send(fixture, windows=2), anchor=2, reuse=count,
                             challenge_reused=False)
        assert resumed["count"] == count, resumed
        successful(send(fixture, windows=2), anchor=2, reuse=count, challenge_reused=True)


def test_challenge_receipt_size_limit(fixture):
    cap = 1024 * 1024
    original = fixture.challenge.read_bytes()
    padded = b" " * (cap - len(original)) + original
    fixture.challenge.write_bytes(padded)
    with worker() as send:
        start = successful(send(fixture), anchor=1, reuse=0, targets=[1], challenge_reused=False)
        count = start["count"]
        successful(send(fixture), anchor=1, reuse=count, targets=[1], challenge_reused=True)
        fixture.challenge.write_bytes(b" " + padded)
        for _ in range(2):
            successful(send(fixture), anchor=1, reuse=count, targets=[1], challenge_reused=False)
        fixture.challenge.write_bytes(padded)
        successful(send(fixture), anchor=1, reuse=count, targets=[1], challenge_reused=False)


def test_suffix_edit_append_and_error(fixture):
    with worker() as send:
        fixture.claim(2)
        start = successful(send(fixture), anchor=1, reuse=0, targets=[2])
        prefix_count = start["count"] - 1
        old_plan = (fixture.plan / "0.plan").read_bytes()
        fixture.install(EDITED)
        fixture.claim(3)
        edited = successful(send(fixture), anchor=1, reuse=prefix_count, targets=[3])
        assert edited["count"] == start["count"], edited
        agrees_with_fresh(fixture, edited)

        fixture.install(APPENDED)
        assert (fixture.plan / "0.plan").read_bytes() != old_plan
        fixture.claim(3, 4)
        appended = successful(send(fixture), anchor=2, reuse=prefix_count, targets=[3, 4])
        assert appended["count"] == edited["count"] + 1, appended
        agrees_with_fresh(fixture, appended)

        fixture.install(EDITED + encode([theorem(4, 0)]))
        rejects_like_fresh(fixture, send, "type mismatch")
        fixture.install(APPENDED)
        recovered = successful(send(fixture), anchor=2, reuse=0, targets=[3, 4])
        assert recovered["count"] == appended["count"], recovered
        successful(send(fixture), anchor=2, reuse=recovered["count"])


def test_prefix_invalidation(fixture):
    bad_prefix = encode(PREFIX[:-1] + [theorem(1, 0), theorem(2)])
    with worker() as send:
        for replace in (False, True):
            successful(send(fixture), anchor=1, reuse=0, targets=[1])
            before = fixture.solution.stat()
            assert len(bad_prefix) == before.st_size
            edit = fixture.solution.with_suffix(".replacement") if replace else fixture.solution
            edit.write_bytes(bad_prefix)
            os.utime(edit, ns=(before.st_atime_ns, before.st_mtime_ns))
            if replace:
                edit.replace(fixture.solution)
            after = fixture.solution.stat()
            assert after.st_size == before.st_size and after.st_mtime_ns == before.st_mtime_ns
            assert (after.st_ino != before.st_ino) == replace
            rejects_like_fresh(fixture, send, "type mismatch")
            fixture.solution.write_bytes(BASE)
        successful(send(fixture), anchor=1, reuse=0, targets=[1])


def test_bad_inputs_and_plan_invalidation(fixture):
    sizes = fixture.plan / "sizes"
    early_plan = fixture.plan / "0.plan"
    good_sizes = sizes.read_bytes()
    first, last = map(int, good_sizes.splitlines())
    shifted_boundary = f"{first - 1}\n{last + 1}\n".encode()
    good_plan = early_plan.read_bytes()
    with worker() as send:
        for path, modified, message in [
            (sizes, b"xyz\n", "invalid window size"),
            (sizes, shifted_boundary, "plan ends a window inside a record"),
            (fixture.solution, BASE[:-5], "truncated solution window"),
            (fixture.solution, BASE + encode([theorem(4)]), "plan ends before the solution"),
            (early_plan, good_plan[:-1], "invalid retirement plan size"),
            # This is the last shared retirement file at checkpoint 1. A
            # well-formed empty list nevertheless discards roots needed by
            # the second theorem.
            (early_plan, struct.pack("<I", 0), "evicted expression"),
        ]:
            successful(send(fixture), anchor=1, reuse=0)
            original = path.read_bytes()
            path.write_bytes(modified)
            rejects_like_fresh(fixture, send, message)
            path.write_bytes(original)

        initial = successful(send(fixture, windows=2), anchor=2, reuse=0)
        # Alter an earlier retirement file without changing which roots are
        # retained. Exact bytes gate reuse before the last shared file.
        words = struct.unpack(f"<{len(good_plan) // 4}I", good_plan)
        assert words[0] == 0 and len(words) >= 3 and words[1] != words[2]
        early_plan.write_bytes(struct.pack(f"<{len(words)}I", 0, *reversed(words[1:])))
        changed = successful(send(fixture, windows=2), anchor=2, reuse=0)
        assert changed["count"] == initial["count"], changed
        agrees_with_fresh(fixture, changed, windows=2)
        assert sizes.read_bytes() == good_sizes


def test_checkpoint_changes(fixture):
    with worker() as send:
        base = successful(send(fixture), anchor=1, reuse=0)
        prefix_count = base["count"] - 1
        successful(send(fixture, windows=2), anchor=2, reuse=prefix_count)
        successful(send(fixture, windows=2), anchor=2, reuse=base["count"])
        successful(send(fixture), anchor=1, reuse=0)
        successful(send(fixture, windows=0), anchor=0, reuse=0)
        successful(send(fixture, windows=0), anchor=0, reuse=base["count"])
        rejects_like_fresh(fixture, send, "checkpoint exceeds the number of windows", windows=3)
        successful(send(fixture), anchor=1, reuse=0)


def test_checkpoint_restores_symbol_tables(fixture):
    prefix = encode(PREFIX + [
        {"in": 9, "str": {"pre": 0, "str": "prefixSparseName"}},
        {"il": 8, "succ": 0},
    ])

    def name(index, parent, text):
        return {"in": index, "str": {"pre": parent, "str": text}}

    def suffix(text):
        return [name(5, 9, text), name(12, 5, "suffixSparseName"),
                {"il": 1, "succ": 8}, {"il": 20, "max": [8, 1]}, theorem(2)]

    def install(rows):
        tail = encode(rows)
        fixture.solution.write_bytes(prefix + tail)
        (fixture.plan / "sizes").write_text(f"{len(prefix)}\n{len(tail)}\n")

    with worker() as send:
        install(suffix("original"))
        initial = successful(send(fixture), anchor=1, reuse=0)
        install(suffix("changed"))
        resumed = successful(send(fixture), anchor=1, reuse=initial["count"] - 1)
        agrees_with_fresh(fixture, resumed)
        for row, diagnostic in [
            (name(5, 12, "stale"), "undefined name index 12"),
            ({"il": 1, "succ": 20}, "undefined level index 20"),
            (name(9, 0, "rebinding"), "name index 9 is already bound"),
            ({"il": 8, "succ": 0}, "level index 8 is already bound"),
        ]:
            install(suffix("original"))
            successful(send(fixture, mode="full"), anchor=1, reuse=0)
            install([row, theorem(2)])
            rejects_like_fresh(fixture, send, diagnostic)


def test_append_without_lf(fixture):
    without_lf = BASE[:-1]
    tail = encode([theorem(4, 7)])
    fixture.install(without_lf)
    sizes = fixture.plan / "sizes"
    base_sizes = sizes.read_bytes()
    with worker() as send:
        base = successful(send(fixture, windows=2), anchor=2, reuse=0)
        successful(send(fixture, windows=2), anchor=2, reuse=base["count"])
        # Keep the manifest's old boundary exactly at EOF and claim the new
        # bytes start a window despite the missing separator in the input.
        fixture.solution.write_bytes(without_lf + tail)
        sizes.write_bytes(base_sizes + f"{len(tail)}\n".encode())
        (fixture.plan / "2.plan").write_bytes(struct.pack("<I", 0))
        rejects_like_fresh(fixture, send, "plan ends a window inside a record", windows=2)

        fixture.install(without_lf)
        successful(send(fixture, windows=2), anchor=2, reuse=0)
        fixture.install(BASE + tail)
        fixture.claim(4)
        valid = successful(send(fixture, windows=2), anchor=2, reuse=0, targets=[4])
        assert valid["count"] == base["count"] + 1, valid
        agrees_with_fresh(fixture, valid, windows=2)


def test_first_snapshot_keeps_raw_bytes(fixture):
    raw = BASE[:-1]
    fixture.install(raw)
    source = fixture.solution
    fifo = source.with_name("solution.fifo")
    os.mkfifo(fifo)
    producer = (
        "import shutil, sys\n"
        "with open(sys.argv[1], 'wb', buffering=0) as stream:\n"
        "    shutil.copyfileobj(sys.stdin.buffer, stream, length=7)\n"
    )
    with worker() as send:
        with source.open("rb") as incoming:
            writer = subprocess.Popen([sys.executable, "-c", producer, str(fifo)], stdin=incoming)
            try:
                fixture.solution = fifo
                first = successful(send(fixture, windows=2), anchor=2, reuse=0, targets=[1])
                assert writer.wait(timeout=5) == 0
            finally:
                if writer.poll() is None:
                    writer.kill()
                    writer.wait()
        fixture.solution = source
        # The parser synthesizes a final LF, but the captured solution must
        # still match the original file byte for byte and reach EOF there.
        successful(send(fixture, windows=2), anchor=2, reuse=first["count"], challenge_reused=True)
        source.write_bytes(raw + b"\n")
        rejected(send(fixture, mode="full", windows=2), "plan ends before the solution")
        source.write_bytes(raw[:-7])
        rejected(send(fixture, mode="full", windows=2), "truncated solution window")
        source.write_bytes(raw)
        successful(send(fixture, windows=2), anchor=2, reuse=0, challenge_reused=False)


def test_shortened_export(fixture):
    fixture.install(BASE + encode([{"in": 5, "str": {"pre": 0, "str": "trailingWindow"}}]))
    with worker() as send:
        successful(send(fixture), anchor=2, reuse=0)
        # Removing a final name-only window leaves the two earlier plans byte-identical.
        # A fresh plan directory has no third file for an ineligible hit to read.
        fixture.plan = fixture.plan.parent / "short-plan"
        fixture.install(BASE)
        fixture.claim(1)
        reply = successful(send(fixture), anchor=1, reuse=0)
        agrees_with_fresh(fixture, reply)


def test_cli(fixture):
    directory = fixture.plan.parent / "session"
    command = [str(ROOT / "window-cache"), "--session-dir", str(directory)]
    paths = [fixture.challenge, fixture.solution, fixture.plan]

    def verify(*options, ok=True):
        result = subprocess.run([*command, "verify", *options, *paths],
                                capture_output=True, text=True, timeout=30)
        assert (result.returncode == 0) == ok, (result.stdout, result.stderr)
        if ok:
            assert "justified axiom prefixIdentity" in result.stdout, result.stdout
        return result

    def stop():
        subprocess.run([*command, "stop"], check=True, timeout=10)
        assert not (directory / "socket").exists()

    try:
        with ThreadPoolExecutor(max_workers=3) as pool:
            results = [future.result() for future in [pool.submit(verify) for _ in range(3)]]
        assert sum("reused 0 " in r.stderr for r in results) == 1
        assert sum("checked 0," in r.stderr for r in results) == 2
        assert "reused 0 " in verify("--full-refresh").stderr
        from_pipe = subprocess.run([*command, "verify", fixture.challenge, "-", fixture.plan],
                                   input=fixture.solution.read_bytes(), capture_output=True, timeout=30)
        assert from_pipe.returncode == 0 and b"checked 0," in from_pipe.stderr, from_pipe
        assert not list(directory.glob("client-input-*"))
        fixture.claim(1, impossible=True)
        assert "not justified" in verify(ok=False).stderr
        fixture.claim(1)
        assert "reused 0 " in verify().stderr
        stop()
        assert "reused 0 " in verify().stderr
    finally:
        stop()


def main():
    tests = [test_challenge_refresh_and_restart, test_challenge_receipt_requires_whole_solution_hit,
             test_challenge_receipt_size_limit, test_suffix_edit_append_and_error,
             test_prefix_invalidation, test_bad_inputs_and_plan_invalidation,
             test_checkpoint_changes, test_checkpoint_restores_symbol_tables,
             test_append_without_lf, test_first_snapshot_keeps_raw_bytes, test_shortened_export, test_cli]
    with TemporaryDirectory() as tmp:
        for test in tests:
            test(Fixture(Path(tmp) / test.__name__))
    print(f"all {len(tests)} incremental differential scenarios passed")


if __name__ == "__main__":
    main()
