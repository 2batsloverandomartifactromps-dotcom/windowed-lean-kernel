"""Measure certificate reuse on the pinned toolchain's six-module Init.Core graph."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from resident import worker_stats


PROJECT = Path(__file__).resolve().parents[3]
MODULES = sorted(["Init.Prelude", "Init.Coe", "Init.Notation", "Init.Tactics", "Init.SizeOf", "Init.Core"])
BUDGETS = [None, 8_000_000, 32_000_000]


def run_pair(lib, budget, scratch, log, trial, writer):
    env = dict(os.environ, TMPDIR=scratch, LEAN_NUM_THREADS="4")
    env.pop("WINDOW_GRAPH_CACHE_WORDS", None)
    env.pop("WINDOW_GRAPH_SNAPSHOT_BYTES", None)
    if budget is not None:
        env["WINDOW_GRAPH_CACHE_WORDS"] = str(budget)
    request = json.dumps({"root": "Init.Core", "searchPath": [str(lib)], "mode": "auto"}) + "\n"
    ticks = os.sysconf("SC_CLK_TCK")
    with subprocess.Popen([PROJECT / ".lake/build/bin/window-graph", "--worker"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, stderr=log, text=True, env=env) as worker:
        proc = Path("/proc") / str(worker.pid)
        try:
            for phase in ("seed", "repeat"):
                (proc / "clear_refs").write_text("5\n")
                user, system, _ = worker_stats(proc)
                start = time.monotonic()
                worker.stdin.write(request)
                worker.stdin.flush()
                line = worker.stdout.readline()
                elapsed = time.monotonic() - start
                if not line:
                    raise RuntimeError("graph worker exited before replying")
                end_user, end_system, rss = worker_stats(proc)
                reply = json.loads(line)
                if not reply.get("ok") or sorted(reply["checked"] + reply["reused"]) != MODULES:
                    raise RuntimeError(f"unexpected coverage of Init.Core: {reply}")
                if phase == "seed" and reply["reused"]:
                    raise RuntimeError("empty worker reported a cache hit")
                cpu = (end_user - user + end_system - system) / ticks
                writer.writerow([trial, budget or "default", phase, f"{elapsed:.5f}", f"{cpu:.2f}", rss,
                                 len(reply["checked"]), len(reply["reused"]), ",".join(reply["reused"])])
        finally:
            worker.stdin.close()
        if worker.wait(timeout=30) != 0:
            raise RuntimeError("graph worker failed to shut down")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lib", type=Path, default=PROJECT / ".lake/toolchain/lib/lean")
    args = parser.parse_args()
    args.output.mkdir()
    lib = args.lib.resolve(strict=True)
    with TemporaryDirectory(dir=args.output) as work, (args.output / "worker.log").open("wb") as log, \
            (args.output / "runs.tsv").open("w") as stats:
        writer = csv.writer(stats, delimiter="\t", lineterminator="\n")
        writer.writerow(["trial", "budget_words", "phase", "wall_s", "cpu_s", "worker_peak_rss_KiB",
                         "checked", "reused", "reused_modules"])
        for trial in range(3):
            for budget in BUDGETS[trial:] + BUDGETS[:trial]:
                run_pair(lib, budget, str(Path(work).resolve()), log, trial + 1, writer)
                stats.flush()


if __name__ == "__main__":
    main()
