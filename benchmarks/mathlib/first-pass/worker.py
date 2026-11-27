"""Time the first and only request of a new native checker in a capped cgroup."""
import argparse
import csv
import json
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RESIDENT = runpy.run_path(str(HERE.parent / "incremental/resident.py"))
evict = runpy.run_path(str(HERE.parent / "cold-cap.py"))["evict_and_count_cached_pages"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("output", type=Path)
    modes = parser.add_subparsers(dest="kind", required=True)
    export = modes.add_parser("export")
    export.add_argument("private_solution", type=Path)
    export.add_argument("plan", type=Path)
    export.add_argument("challenge", type=Path)
    graph = modes.add_parser("graph")
    graph.add_argument("lean_library", type=Path)
    args = parser.parse_args()
    group = RESIDENT["cgroup_dir"]()
    if (group / "memory.max").read_text().strip() != str(2**31) or (group / "memory.swap.max").read_text().strip() != "0":
        parser.error("run in a fresh cgroup with MemoryMax=2G and MemorySwapMax=0")
    out = args.output.resolve()
    out.mkdir()
    if args.kind == "export":
        if (RESIDENT["digest"](args.private_solution) != RESIDENT["MATHLIB_SHA256"] or
                RESIDENT["digest"](args.challenge) != RESIDENT["PRIME_SHA256"]):
            parser.error("unexpected mathlib or prime challenge bytes")
        resident, pages = evict(args.private_solution)
        (out / "residency.log").write_text(f"{resident}/{pages} pages resident\n")
        if resident:
            raise RuntimeError("private solution still has resident pages")
        request = dict(solution=str(args.private_solution.resolve()), plan=str(args.plan.resolve()),
                       challenge=str(args.challenge.resolve()), mode="auto")
    else:
        root = "Init.Data.Nat.Gcd"
        request = dict(root=root, searchPath=[str(args.lean_library.resolve())], mode="full")

    with TemporaryDirectory(dir=out) as scratch, (out / "stderr").open("w") as log:
        env = dict(os.environ, LEAN_NUM_THREADS="4", TMPDIR=scratch)
        for key in ("WINDOW_GRAPH_CACHE_WORDS", "WINDOW_GRAPH_SNAPSHOT_BYTES"):
            env.pop(key, None)
        command = ["/usr/bin/time", "-f", "%e %U %S %M %x", "-o", out / "time",
                   args.checker.resolve(), "--worker"]
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=log, text=True, env=env) as timed:
            try:
                timed.stdin.write(json.dumps(request) + "\n")
                timed.stdin.flush()
                reply = json.loads(timed.stdout.readline())
                # The worker is waiting for another request. Its process I/O counters
                # include bytes served from file cache as well as physical disk I/O.
                proc = Path("/proc")
                child, = (proc / f"{timed.pid}/task/{timed.pid}/children").read_text().split()
                (out / "proc-io.txt").write_text((proc / child / "io").read_text())
            finally:
                timed.stdin.close()
            if timed.wait():
                raise RuntimeError(f"native worker failed; see {out / 'stderr'}")
    (out / "reply.json").write_text(json.dumps(reply, indent=2) + "\n")
    if not reply.get("ok") or reply["reused"]:
        raise RuntimeError(f"expected a successful first check: {reply}")
    if args.kind == "export":
        if (reply["count"], reply["challengeCount"], reply["targets"], reply["challengeReused"]) != (
                RESIDENT["SOLUTION_COUNT"], RESIDENT["PRIME_COUNT"], [RESIDENT["PRIME_TARGET"]], False):
            raise RuntimeError(f"unexpected first verification: {reply}")
    else:
        expected = json.loads((HERE / "2026-11-27/modules.json").read_text())
        if sorted(reply["checked"]) != expected:
            raise RuntimeError(f"unexpected import closure: {reply}")
    events = RESIDENT["memory_events"](group)
    with (out / "group.tsv").open("w") as f:
        table = csv.writer(f, delimiter="\t", lineterminator="\n")
        table.writerow(["memory_peak_B", "swap_B", "oom_kills"])
        table.writerow([int((group / "memory.peak").read_text()), int((group / "memory.swap.peak").read_text()),
                        events["oom_kill"]])
    if events["oom_kill"]:
        raise RuntimeError("worker cgroup recorded an OOM kill")


if __name__ == "__main__":
    main()
