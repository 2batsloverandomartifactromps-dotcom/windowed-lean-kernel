"""Compare two full replay builds on the pinned mathlib proof, in ABBA order."""
import argparse
import csv
import os
from pathlib import Path
import runpy
import shlex
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PEERS = runpy.run_path(str(HERE.parent / "peers/run.py"))
CLAIM_DIGEST = "7465ad7f44b86a83d628d9588c0f6455df5931bc14bc722dff105a1e529905f6"


def counted_checker(work, checker, mode):
    """Count only the checking stage, preserving its user and memory cgroup."""
    counters = work / "perf.tsv"
    counters.touch(mode=0o600)
    cmd = ["perf", "stat", "--no-big-num", "-x", ";", "-o", str(counters),
           "-e", "instructions:u,cycles:u", "--"]
    if mode == "sudo":
        cmd = ["sudo", "-n", *cmd, "setpriv", "--reuid", str(os.getuid()),
               "--regid", str(os.getgid()), "--init-groups", "--no-new-privs"]
    check_group = 'test "$(cat /proc/self/cgroup)" = "$1" || exit 125\nshift\nexec "$@"'
    script = work / "checker"
    # sudo can remove the worker and profiler settings supplied by trial.sh.
    # Forward their exact values as arguments to the unprivileged checker.
    forward = "".join(f'if [ "${{{key}+x}}" ]; then set -- {key}="${key}" "$@"; fi\n'
                      for key in ("LEAN_NUM_THREADS", "LEAN_STACK_SIZE_KB", "WINDOW_PROFILE"))
    script.write_text("#!/bin/sh\nset -eu\nset -- " + shlex.quote(str(checker)) + ' "$@"\n'
                      + forward + shlex.join(cmd + ["sh", "-c", check_group, "sh"])
                      + ' "$(cat /proc/self/cgroup)" env "$@"\n')
    script.chmod(0o700)
    return script


def read_counters(path):
    with path.open() as stream:
        events = {r[2]: int(r[0]) for r in csv.reader(stream, delimiter=";")
                  if len(r) > 2 and r[2] in {"instructions:u", "cycles:u"}}
    return [events["instructions:u"], events["cycles:u"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("before_checker", "before_planner", "after_checker", "after_planner",
                 "private_mathlib", "prime_challenge", "output"):
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("--cores", default="0-3")
    parser.add_argument("--workers", type=int, default=4, help="solution workers in both executables")
    parser.add_argument("--cold-limit", default="2G", help="systemd MemoryMax for each trial (default 2G)")
    parser.add_argument("--perf", choices=("user", "sudo"),
                        help="count user-mode instructions and cycles during checking")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    digest = PEERS["digest"]
    if digest(args.private_mathlib) != PEERS["MATHLIB_SHA256"] or digest(args.prime_challenge) != CLAIM_DIGEST:
        parser.error("unexpected benchmark input digest")
    args.output.mkdir()
    with (args.output / "hashes.tsv").open("w") as out:
        for label in ("before_checker", "before_planner", "after_checker", "after_planner",
                      "private_mathlib", "prime_challenge"):
            print(label, digest(getattr(args, label)), sep="\t", file=out)
    with (args.output / "runs.tsv").open("w") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        counter_cols = ["instructions_user", "cycles_user"] if args.perf else []
        writer.writerow(["run", "plan_s", "check_s", "wall_s", "cpu_s", "rss_KiB",
                         "cgroup_peak_B", "swap_B", "oom_kills", *counter_cols])
        for i, which in enumerate(("before", "after", "after", "before"), 1):
            checker, planner = (getattr(args, f"{which}_{tool}") for tool in ("checker", "planner"))
            trial = args.output / f"{i}-{which}"
            counts = []
            with TemporaryDirectory(dir=args.output) as tmp:
                work = Path(tmp)
                program = counted_checker(work, checker, args.perf) if args.perf else checker
                result = PEERS["run_trial"]("windowed", checker.parent, args.private_mathlib,
                    args.prime_challenge.read_bytes(), trial, "cold", args.cores, program,
                    window_workers=args.workers, challenge_count=382, window_planner=planner, cold_limit=args.cold_limit)
                if args.perf and result == "accepted":
                    (work / "perf.tsv").replace(trial / "perf.tsv")
                    counts = read_counters(trial / "perf.tsv")
            if result != "accepted" or "justified axiom Nat.exists_infinite_primes" not in (trial / "checker.log").read_text().splitlines():
                raise RuntimeError(f"missing accepted prime theorem in {trial}")
            with (trial / "phases.tsv").open() as phases, (trial / "group.tsv").open() as group:
                stages = list(csv.DictReader(phases, delimiter="\t"))
                row, = csv.DictReader(group, delimiter="\t")
            seconds = [float(stage["wall_s"]) for stage in stages]
            cpu = sum(float(stage[k]) for stage in stages for k in ("user_s", "system_s"))
            writer.writerow([trial.name, *seconds, f"{sum(seconds):.2f}", f"{cpu:.2f}",
                max(int(s["peak_rss_KiB"]) for s in stages), row["memory_peak_bytes"], row["swap_peak_bytes"],
                row["oom_kills"], *counts])
            out.flush()
            print(f"{trial.name} accepted in {sum(seconds):.2f} s", flush=True)


if __name__ == "__main__":
    main()
