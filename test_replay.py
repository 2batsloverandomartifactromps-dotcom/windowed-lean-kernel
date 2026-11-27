"""Exercise the checker across eviction boundaries. Run after building both executables."""
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from native_checker import RUNTIME_MARKER, build_stamp, selected_checker

ROOT = Path(__file__).resolve().parent
CHECKER = selected_checker()
PLANNER = ROOT / "retention"


def write(path, rows):
    path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))


def binder(kind, index, domain, body):
    return {"ie": index, kind: {"name": 0, "type": domain, "body": body,
                                 "binderInfo": "default"}}


def test_native_selection(binaries):
    binaries.mkdir()
    base, tuned, stamp = (binaries / n for n in ("window-check", "window-check-pgo", "window-check-pgo.source"))
    base.write_bytes(b"a")
    tuned.write_bytes(b"b")
    assert selected_checker(binaries) == base
    stamp.write_text(build_stamp(base))
    assert selected_checker(binaries) == tuned
    stamp.write_text(build_stamp(base) + RUNTIME_MARKER)
    assert selected_checker(binaries) == tuned
    replacement = binaries / "replacement"
    replacement.write_bytes(b"c")
    replacement.replace(base)
    assert selected_checker(binaries) == base


def test_planner_io(plan):
    # Split CR and LF across regular-file blocks, span multiple blocks, and
    # end without LF. The piped form also exercises short reads.
    block_size = 1 << 20
    rows = [b" " * (block_size - 1) + b"\r\n",
            b'{"bvar":0,"ie":0}\r\n',
            b" " * (2 * block_size + 11) + b'{"app":{"arg":0,"fn":0},"ie":1}\r\n',
            b'{"app":{"arg":1,"fn":0},"ie":2}\r\r']
    payload = b"".join(rows)
    path = plan.parent / "planner-rows"
    path.write_bytes(payload)
    pipe_plan = plan.with_name("pipe-plan")
    with path.open("rb") as source:
        subprocess.run([PLANNER, plan, "1"], stdin=source, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([PLANNER, pipe_plan, "1"], input=payload, check=True, stdout=subprocess.DEVNULL)
    for result in (plan, pipe_plan):
        assert (result / "sizes").read_text() == "".join(f"{len(row)}\n" for row in rows)
        for w, words in enumerate([(0,), (0, 0), (0, 1), (2, 0, 1)]):
            assert (result / f"{w}.plan").read_bytes() == struct.pack(f"<{len(words)}I", *words)

    broken = subprocess.run([PLANNER, plan, "1"], input=rows[0] + b'"' + b"x" * (block_size + 1),
                            capture_output=True)
    assert broken.returncode == 1
    assert b"line 2: unterminated string" in broken.stderr, broken.stderr


def test_planner_application(plan):
    # The planner extracts indices as hints. Leading zeroes exercise the
    # eight-digit path without creating millions of preceding expressions.
    rows = [b'{"bvar":0,"ie":0}\n',
            b'{"app":{"arg":00000000,"fn":00000000},"ie":00000001}\n',
            b'{"app":{"arg":000000001,"fn":00000000},"ie":00000002}\n']
    subprocess.run([PLANNER, plan, "1"], input=b"".join(rows), check=True,
                   stdout=subprocess.DEVNULL)
    assert (plan / "sizes").read_text() == "".join(f"{len(row)}\n" for row in rows)
    for w, words in enumerate([(0, 0), (0, 1), (2, 0, 1)]):
        assert (plan / f"{w}.plan").read_bytes() == struct.pack(f"<{len(words)}I", *words)

    overflow = rows[1].replace(b'"arg":00000000', b'"arg":4294967296')
    broken = subprocess.run([PLANNER, plan, "1"], input=rows[0] + overflow,
                            capture_output=True)
    assert broken.returncode == 1
    assert b"line 2: unrepresentable index" in broken.stderr, broken.stderr


def main():
    prefix = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "windowIdentity"}},
        {"ie": 0, "sort": 0}, {"ie": 1, "bvar": 0}, {"ie": 2, "bvar": 1},
        binder("forallE", 3, 1, 2), binder("forallE", 4, 0, 3),
    ]
    proof = prefix + [binder("lam", 5, 1, 1), binder("lam", 6, 0, 5),
                      {"thm": {"name": 1, "type": 4, "value": 6, "levelParams": []}}]
    claim = prefix + [{"axiom": {"name": 1, "type": 4, "levelParams": [], "isUnsafe": False}}]
    with TemporaryDirectory() as tmp:
        data = Path(tmp)
        test_native_selection(data / "binaries")
        test_planner_io(data / "plan-io")
        test_planner_application(data / "plan-app")
        challenge, solution, plan = (data / n for n in ("challenge", "solution", "plan"))

        def setup(rows):
            write(solution, rows)
            with solution.open("rb") as source:
                subprocess.run([PLANNER, plan, "3"], stdin=source, check=True,
                               stdout=subprocess.DEVNULL)

        def run(ok, message):
            p = subprocess.run([CHECKER, challenge, solution, plan], capture_output=True, text=True)
            output = p.stdout + p.stderr
            assert (p.returncode == 0) == ok and message in output, output
            if not ok:
                assert "justified axiom windowIdentity" not in p.stdout

        setup(proof)
        write(challenge, claim)
        run(True, "justified axiom windowIdentity")
        # The theorem's name still matches, but the challenge now asks for ∀ P : Prop, P.
        write(challenge, prefix + [binder("forallE", 5, 0, 1),
              {"axiom": {"name": 1, "type": 5, "levelParams": [], "isUnsafe": False}}])
        run(False, "not justified")
        write(challenge, claim)
        # Drop a needed root, then attempt to substitute a different ID for it.
        (plan / "0.plan").write_bytes(struct.pack("<I", 0))
        run(False, "evicted expression 0")
        (plan / "0.plan").write_bytes(struct.pack("<II", 0, 99999))
        run(False, "retention ID beyond the input")
        setup(proof[:-1] + [{"thm": {"name": 1, "type": 4, "value": 0, "levelParams": []}}])
        run(False, "type mismatch")
        setup(proof[:-1])
        run(False, "not justified")
        # A valid prefix and its plan cannot silently accept unconsumed solution bytes.
        write(solution, proof)
        run(False, "plan ends before the solution")
        # Use a longer first window for exports with late prelude declarations.
        # Check both the offset of the following boundary and the accepted receipt.
        with solution.open("rb") as source:
            subprocess.run([PLANNER, plan, "2", "5"], stdin=source, check=True,
                           stdout=subprocess.DEVNULL)
        lines = solution.read_bytes().splitlines(keepends=True)
        sizes = [sum(map(len, lines[lo:hi])) for lo, hi in [(0, 5), (5, 7), (7, 9), (9, 10)]]
        assert list(map(int, (plan / "sizes").read_text().splitlines())) == sizes
        run(True, "justified axiom windowIdentity")
        # A single logical record spanning three reads, followed by short records
        # and a final record without LF. All bytes belong to the same plan window.
        original = solution.read_bytes()
        padded = b" " * (2 * 4 * 1024 * 1024 + 11) + original.rstrip(b"\n")
        solution.write_bytes(padded)
        with solution.open("rb") as source:
            subprocess.run([PLANNER, plan, "100"], stdin=source, check=True,
                           stdout=subprocess.DEVNULL)
        run(True, "justified axiom windowIdentity")
        solution.write_bytes(padded[:-3])
        run(False, "truncated solution window")
        # An invalid declaration must be reported before processing a malformed later window.
        setup(proof[:-1] + [{"thm": {"name": 1, "type": 4, "value": 0, "levelParams": []}}])
        with solution.open("rb") as source:
            subprocess.run([PLANNER, plan, "10"], stdin=source, check=True,
                           stdout=subprocess.DEVNULL)
        with solution.open("ab") as output:
            output.write(b"?\n")
        with (plan / "sizes").open("a") as manifest:
            manifest.write("2\n")
        (plan / "1.plan").write_bytes(struct.pack("<I", 0))
        run(False, "type mismatch")

        # Exercise application rows through the CLI, with explicit plans so
        # malformed inputs reach the checker rather than the planner.
        write(solution, proof)
        before_app = solution.read_bytes()

        def append_app(row, carried=None):
            solution.write_bytes(before_app + row)
            if carried is None:
                (plan / "sizes").write_text(f"{len(before_app) + len(row)}\n")
                (plan / "0.plan").write_bytes(struct.pack("<I", 0))
            else:
                (plan / "sizes").write_text(f"{len(before_app)}\n{len(row)}\n")
                (plan / "0.plan").write_bytes(struct.pack("<" + "I" * (1 + len(carried)), 0, *carried))
                (plan / "1.plan").write_bytes(struct.pack("<I", 0))

        canonical = b'{"app":{"arg":1,"fn":0},"ie":7}\n'
        append_app(canonical)
        run(True, "justified axiom windowIdentity")
        append_app(b' {"ie":7, "app":{"fn":0,"arg":1}}\r\n')
        run(True, "justified axiom windowIdentity")
        append_app(b'{"app":{"arg":01,"fn":0},"ie":7}\n')
        run(False, "line 11: expected a decimal number")
        append_app(b'{"app":{"arg":7,"fn":8},"ie":7}\n')
        run(False, "line 11: undefined expression 8")
        # Exercise both digit groups and the fallback at eleven digits.
        append_app(b'{"app":{"arg":1,"fn":01234567},"ie":7}\n')
        run(False, "line 11: expected a decimal number")
        for fn in (b"9876", b"7654321", b"87654321", b"9876543210", b"19876543210"):
            append_app(b'{"app":{"arg":1,"fn":' + fn + b'},"ie":7}\n')
            run(False, f"line 11: undefined expression {fn.decode()}")
        append_app(canonical, carried=(0, 1))
        run(True, "justified axiom windowIdentity")
        append_app(b'{"bvar":0,"ie":7}\n'
                   b'{"app":{"arg":7,"fn":0},"ie":8}\n'
                   b'{"app":{"arg":0,"fn":7},"ie":9}\n', carried=(0,))
        run(True, "justified axiom windowIdentity")
        append_app(canonical, carried=(1,))
        run(False, "line 11: evicted expression 0 is needed again")

        def append_split_app(row, following=b""):
            # The first 4 MiB read ends eight bytes into the application row.
            padding = b" " * (4 * 1024 * 1024 - 8 - len(before_app))
            solution.write_bytes(padding + before_app + row + following)
            (plan / "sizes").write_text(f"{solution.stat().st_size}\n")
            (plan / "0.plan").write_bytes(struct.pack("<I", 0))

        append_split_app(canonical, b'{"bvar":0,"ie":8}\n')
        run(True, "justified axiom windowIdentity")
        append_split_app(canonical.replace(b'"app"', b'"apq"', 1))
        run(False, "line 11: unknown key (byte 1)")
        append_split_app(canonical, b"?\n")
        run(False, f"line 12: expected a JSON object (byte {len(canonical)})")
    print("all replay checks passed")


if __name__ == "__main__":
    main()
