"""Compare two full replay builds on the pinned mathlib proof, in ABBA order."""
import argparse
import csv
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
PEERS = runpy.run_path(str(HERE.parent / "peers/run.py"))
CLAIM_DIGEST = "7465ad7f44b86a83d628d9588c0f6455df5931bc14bc722dff105a1e529905f6"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("before_checker", "before_planner", "after_checker", "after_planner",
                 "private_mathlib", "prime_challenge", "output"):
        parser.add_argument(name, type=lambda path: Path(path).resolve())
    parser.add_argument("--cores", default="0-3")
    args = parser.parse_args()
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
        writer.writerow(["run", "plan_s", "check_s", "wall_s", "cpu_s", "rss_KiB", "cgroup_peak_B", "swap_B", "oom_kills"])
        for i, which in enumerate(("before", "after", "after", "before"), 1):
            checker, planner = (getattr(args, f"{which}_{tool}") for tool in ("checker", "planner"))
            trial = args.output / f"{i}-{which}"
            result = PEERS["run_trial"]("windowed", checker.parent, args.private_mathlib,
                args.prime_challenge.read_bytes(), trial, "cold", args.cores, checker,
                challenge_count=382, window_planner=planner)
            if result != "accepted" or "justified axiom Nat.exists_infinite_primes" not in (trial / "checker.log").read_text().splitlines():
                raise RuntimeError(f"missing accepted prime theorem in {trial}")
            with (trial / "phases.tsv").open() as phases, (trial / "group.tsv").open() as group:
                stages = list(csv.DictReader(phases, delimiter="\t"))
                row, = csv.DictReader(group, delimiter="\t")
            seconds = [float(stage["wall_s"]) for stage in stages]
            cpu = sum(float(stage[k]) for stage in stages for k in ("user_s", "system_s"))
            writer.writerow([trial.name, *seconds, f"{sum(seconds):.2f}", f"{cpu:.2f}",
                max(int(s["peak_rss_KiB"]) for s in stages), row["memory_peak_bytes"], row["swap_peak_bytes"], row["oom_kills"]])
            out.flush()
            print(f"{trial.name} accepted in {sum(seconds):.2f} s", flush=True)


if __name__ == "__main__":
    main()
