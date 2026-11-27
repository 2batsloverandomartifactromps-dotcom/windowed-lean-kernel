"""Benchmark pinned peer kernels against the windowed checker on the Arena export."""
import csv
import hashlib
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
MATHLIB_SHA256 = "f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec"
evict_and_count = runpy.run_path(str(HERE.parent / "cold-cap.py"))["evict_and_count_cached_pages"]
ORDERS = [
    ("gruszka", "nano-lean", "kefir", "con-ron", "windowed"),
    ("windowed", "con-ron", "nano-lean", "gruszka", "kefir"),
    ("kefir", "gruszka", "windowed", "con-ron", "nano-lean"),
]


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run_trial(kernel, binaries, proof, challenge_bytes, out, mode, cores, window_checker=None, window_workers=4,
              challenge_count=0, window_planner=None, cold_limit="2G"):
    out.mkdir()
    cap = cold_limit if mode == "cold" else "20G"
    if mode == "cold":
        resident, total = evict_and_count(proof)
        (out / "residency.log").write_text(f"{resident}/{total} pages resident\n")
        if resident:
            raise RuntimeError("cold proof file still contains resident pages")
    else:
        subprocess.run(["cat", proof], stdout=subprocess.DEVNULL, check=True)
    with TemporaryDirectory(dir=proof.parent) as scratch:
        (Path(scratch) / "challenge.ndjson").write_bytes(challenge_bytes)
        with (out / "service.log").open("w") as log:
            result = subprocess.run([
                "systemd-run", "--user", "--wait", "--pipe",
                *([f"--setenv=WINDOW_BENCH_WORKERS={window_workers}"] if window_workers != 4 else []),
                *([f"--setenv=WINDOW_BENCH_CLAIMS={challenge_count}"] if challenge_count else []),
                "-p", f"MemoryMax={cap}",
                "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "-p", "LimitCORE=0",
                "-p", "LimitSTACK=1073741824", "/usr/bin/taskset", "-c", cores, "/bin/bash",
                HERE / "trial.sh", kernel, binaries, proof, scratch, out,
                *([window_checker or PROJECT / ".lake/build/bin/window-check"] if window_checker or window_planner else []),
                *([window_planner] if window_planner else []),
            ], stdout=log, stderr=subprocess.STDOUT)
    with (out / "group.tsv").open() as f:
        group, = csv.DictReader(f, delimiter="\t")
    if result.returncode or group["exit"] != "0":
        if mode == "cold" and int(group["oom_kills"]) > 0:
            return "memory limit"
        raise RuntimeError(f"unexpected failure in {out}")
    return "accepted"


def main(binaries, proof, out, cores):
    if digest(proof) != MATHLIB_SHA256:
        raise RuntimeError("mathlib digest differs from the pinned Arena export")
    with proof.open("rb") as f:
        header = f.readline()
    out.mkdir()
    files = [binaries / n for n in ("susz", "gruszka", "kefir", "con-ron", "nl-fast")]
    files += [PROJECT / "retention", PROJECT / ".lake/build/bin/window-check"]
    with (out / "inputs.log").open("w") as f:
        print(f"{MATHLIB_SHA256}  mathlib.ndjson", f"CPU affinity {cores}", sep="\n", file=f)
        for file in files:
            print(digest(file), file.name, file=f)
    for number, order in enumerate(ORDERS, 1):
        for kernel in order:
            trial = out / f"warm-{number}-{kernel}"
            print(trial.name, flush=True)
            run_trial(kernel, binaries, proof, header, trial, "warm", cores)
    # Each cold trial evicts only our private proof inode. From the second pass
    # onward the previous cgroup has exited and no mapping of the file remains.
    with TemporaryDirectory(dir=proof.parent) as scratch:
        cold = Path(scratch) / "mathlib.ndjson"
        subprocess.run(["cp", "--reflink=auto", proof, cold], check=True)
        if digest(cold) != MATHLIB_SHA256:
            raise RuntimeError("cold copy has a different digest")
        cold_results = {}
        for kernel in ORDERS[0]:
            trial = out / f"cold-{kernel}"
            print(trial.name, flush=True)
            verdict = run_trial(kernel, binaries, cold, header, trial, "cold", cores)
            cold_results[kernel] = verdict
            print(verdict, flush=True)
        if cold_results["gruszka"] == "memory limit":
            kernel = "gruszka-one-worker"
            trial = out / f"cold-{kernel}"
            print(trial.name, flush=True)
            print(run_trial(kernel, binaries, cold, header, trial, "cold", cores), flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit("usage: run.py BIN_DIR MATHLIB.ndjson NEW_OUTPUT_DIR CPU_LIST")
    main(*(Path(a).resolve() for a in sys.argv[1:4]), sys.argv[4])
