"""Compare nano-lean's value and term cores on the pinned warm Mathlib prefix."""

import argparse
import csv
from pathlib import Path
import re
import runpy
import shlex
import subprocess
from tempfile import TemporaryDirectory


INCREMENTAL = runpy.run_path(str(Path(__file__).resolve().parents[1] / "incremental/compare.py"))
DIGEST = INCREMENTAL["PEERS"]["digest"]
PREFIX_BYTES = 855_289_457
PREFIX_SHA256 = "bc764c2bb4d68bd9d24903dd077dfe5a75a7747700ae24ee8b05f257b28bbab3"
CHECKER_SHA256 = "c1c025fb2a476aeb869da0347555fe754376019279d5de8233a377c853ea2b00"
FLAGS = ("--quiet", "--threads", "4", "--no-cache")
CORES = "0-3"
ORDER = ("value", "term", "term", "value")
VERDICT = re.compile(r"^(ok|FAIL) (\d+) declarations, (\d+) cached, (\d+) failed in .+?"
                     r"(, interrupted after \d+ of \d+)?$", re.M)
COLUMNS = (
    "run", "core", "flags", "cpus", "status", "exit", "declarations", "cached", "failed",
    "wall_s", "user_s", "system_s", "cpu_s", "peak_rss_KiB", "instructions_user", "cycles_user",
)


def run_trial(trial, checker, prefix, flags):
    trial.mkdir(mode=0o700)
    subprocess.run(["cat", prefix], stdout=subprocess.DEVNULL, check=True)
    time = trial / "time.tsv"
    perf = trial / "perf.tsv"
    log = trial / "checker.log"
    # Each service runs in an empty working directory. nano-lean reads its
    # default config only from there. The shared perf wrapper preserves cgroups.
    with TemporaryDirectory(dir=trial) as work, log.open("w") as stream:
        work = Path(work)
        measured = INCREMENTAL["counted_checker"](work, checker, "sudo")
        status = subprocess.run([
            "systemd-run", "--user", "--wait", "--pipe", "--quiet", "--working-directory", work,
            "-p", "MemoryMax=16G", "-p", "MemorySwapMax=0", "-p", "LimitCORE=0",
            "-p", "RuntimeMaxSec=330s", "-p", "TimeoutStopSec=15s",
            "taskset", "-c", CORES, "env", "LC_ALL=C",
            "/usr/bin/time", "-q", "-o", time, "-f", "%e\t%U\t%S\t%M",
            "timeout", "--kill-after=15s", "300s", measured, *flags, prefix,
        ], stdout=stream, stderr=subprocess.STDOUT).returncode
        (work / "perf.tsv").replace(perf)
    match = VERDICT.search(log.read_text())
    verdict, count, cached, failed, interrupted = match.groups() if match else ("",) * 5
    elapsed = time.read_text().strip().split("\t") if time.exists() else []
    wall, user, system, rss = elapsed if len(elapsed) == 4 else ("",) * 4
    cpu = f"{float(user) + float(system):.2f}" if user and system else ""
    try:
        instructions, cycles = INCREMENTAL["read_counters"](perf)
    except (ValueError, KeyError):
        instructions = cycles = ""
    if status in {124, 137} or interrupted:
        result = "timeout" if status != 137 else "killed"
    elif verdict == "FAIL":
        result = "check failed"
    elif status == 0 and verdict == "ok" and int(count) > 0 and cached == failed == "0":
        result = "accepted" if wall and cpu and rss and instructions and cycles else "missing measurements"
    else:
        result = "incomplete"
    return (result, status, count, cached, failed, wall, user, system, cpu, rss, instructions, cycles)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checker", "prefix", "output"):
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    args = parser.parse_args()
    if DIGEST(args.checker) != CHECKER_SHA256:
        parser.error("unexpected nano-lean checker digest")
    if args.prefix.stat().st_size != PREFIX_BYTES or DIGEST(args.prefix) != PREFIX_SHA256:
        parser.error("unexpected Mathlib prefix size or digest")
    args.output.mkdir(mode=0o700)
    (args.output / "inputs.sha256").write_text(
        f"{CHECKER_SHA256}  {args.checker}\n{PREFIX_SHA256}  {args.prefix}\n"
    )
    rows = []
    term_failed = False
    with (args.output / "results.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for index, core in enumerate(ORDER, 1):
            flags = (*FLAGS, "--term-core") if core == "term" else FLAGS
            name = f"{index}-{core}"
            if core == "term" and term_failed:
                result = ("skipped after term failure", *("",) * 11)
            else:
                result = run_trial(args.output / name, args.checker, args.prefix, flags)
            term_failed |= core == "term" and result[0] != "accepted"
            row = (name, core, shlex.join(flags), CORES, *result)
            rows.append(dict(zip(COLUMNS, row)))
            writer.writerow(row)
            stream.flush()
            print(f"{name} {result[0]}", flush=True)
    if any(row["status"] != "accepted" for row in rows):
        raise SystemExit("incomplete comparison, see per-trial logs")
    if len({row["declarations"] for row in rows}) != 1:
        raise SystemExit("nano-lean declaration counts differ across cores")


if __name__ == "__main__":
    main()
