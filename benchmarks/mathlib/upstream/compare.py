"""Compare complete mathlib replays with identical input, CPU affinity and cold starts."""

import argparse
import csv
from pathlib import Path
import re
import runpy
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
INCREMENTAL = runpy.run_path(str(HERE.parent / "incremental/compare.py"))
PEERS = INCREMENTAL["PEERS"]
counted_checker = INCREMENTAL["counted_checker"]
read_counters = INCREMENTAL["read_counters"]

TRIALS = (
    ("pin", "16G"),
    ("windowed", "16G"),
    ("upstream-tip", "16G"),
    ("gruszka", "16G"),
    ("nano-lean", "16G"),
    ("nano-lean", "16G"),
    ("gruszka", "16G"),
    ("upstream-tip", "16G"),
    ("windowed", "16G"),
    ("pin", "16G"),
    ("pin", "1792M"),
    ("upstream-tip", "1792M"),
    ("windowed", "1792M"),
    ("gruszka-one-worker", "1792M"),
    ("nano-lean", "1792M"),
    ("upstream-tip-one-worker", "1792M"),
    ("gruszka", "1792M"),
)
CON_LECHE = {"pin", "upstream-tip", "upstream-tip-one-worker"}
COMPARE_CLAIM = CON_LECHE | {"windowed"}
CLAIM = "Nat.exists_infinite_primes"
COLUMNS = (
    "id", "kernel", "cap", "status", "prep_s", "check_s", "wall_s", "cpu_s",
    "peak_rss_KiB", "cgroup_peak_bytes", "swap_peak_bytes", "oom_kills",
    "check_instructions_user", "check_cycles_user",
)


def read_rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def verify_verdict(trial, kernel):
    if kernel in CON_LECHE:
        lines = (trial / "checker.log").read_text().splitlines()
        compared = any(line.startswith("con-leche: accepted 382 declarations,")
                       and "(721845 declarations accepted) (--verified)" in line for line in lines)
        if not compared or f"con-leche: axiom {CLAIM} justified by the solution" not in lines:
            raise RuntimeError(f"missing con-leche verified comparison or justification in {trial}")
    elif kernel == "windowed":
        lines = (trial / "checker.log").read_text().splitlines()
        if ("accepted 721845 solution declarations and 382 challenge declarations" not in lines
                or f"justified axiom {CLAIM}" not in lines):
            raise RuntimeError(f"missing Windowed comparison or justification in {trial}")
    elif kernel in {"gruszka", "gruszka-one-worker"}:
        log = (trial / "checker.log").read_text()
        if "declarations 721845 (blocks " not in log or "accepted" not in log.splitlines():
            raise RuntimeError(f"missing Gruszka acceptance in {trial}")
    elif kernel == "nano-lean":
        log = (trial / "checker.log").read_text()
        if not re.search(r"^ok \d+ declarations, 0 cached, 0 failed in [\d.]+s$", log, re.M):
            raise RuntimeError(f"missing nano-lean full replay in {trial}")


def check_cold(trial):
    resident = (trial / "residency.log").read_text()
    if not re.fullmatch(r"0/[1-9][0-9]* pages resident\n", resident):
        raise RuntimeError(f"solution input was not cold in {trial}")


def trial_row(trial, kernel, cap):
    check_cold(trial)
    group, = read_rows(trial / "group.tsv")
    phases = read_rows(trial / "phases.tsv")
    oom_kills = int(group["oom_kills"])
    if int(group["swap_peak_bytes"]):
        raise RuntimeError(f"unexpected swap use in {trial}")
    if oom_kills and group["exit"] != "0":
        status = "memory limit"
    elif oom_kills or group["exit"] != "0":
        raise RuntimeError(f"unexpected failure in {trial}")
    else:
        status = "accepted"
        if not any(p["stage"] == "check" for p in phases) or any(p["exit"] != "0" for p in phases):
            raise RuntimeError(f"inconsistent phases for accepted trial {trial}")
        verify_verdict(trial, kernel)
    prep = sum(float(p["wall_s"]) for p in phases if p["stage"] != "check")
    checking = [p for p in phases if p["stage"] == "check"]
    check = sum(float(p["wall_s"]) for p in checking)
    counters = ["NA", "NA"]
    if status == "accepted":
        counters = read_counters(trial / "perf.tsv")

    totals = ["NA", "NA", "NA"]
    if status == "accepted":
        cpu = sum(float(p[column]) for p in phases for column in ("user_s", "system_s"))
        rss = max(int(p["peak_rss_KiB"]) for p in phases)
        totals = [f"{prep + check:.2f}", f"{cpu:.2f}", rss]
    return [
        trial.name, kernel, cap, status, f"{prep:.2f}", f"{check:.2f}" if checking else "NA",
        *totals, group["memory_peak_bytes"], group["swap_peak_bytes"], oom_kills, *counters,
    ]


def solution_phases(trial, kernel):
    log = (trial / "checker.log").read_text()
    if kernel == "windowed":
        match = re.search(r"^solution phase ms: read\+retire=(\d+) index\+mark=(\d+) check=(\d+)$",
                          log, re.M)
        if not match:
            raise RuntimeError(f"missing window phase timings in {trial}")
        read, index, check = (int(value) / 1000 for value in match.groups())
        setup = read + index
    else:
        # The first parse clock includes index construction. The next parse
        # clock starts at the same origin and includes the solution check.
        match = re.search(r"^con-leche: stats: phases: parse ([\d.]+)s "
                          r"\(index ([\d.]+)s\), check ([\d.]+)s$", log, re.M)
        if not match:
            raise RuntimeError(f"missing con-leche phase timings in {trial}")
        setup, index, check = map(float, match.groups())
    pools = re.findall(r"^con-leche: stats: check pool: ([\d.]+)s wall,", log, re.M)
    if not pools:
        raise RuntimeError(f"missing challenge pool timing in {trial}")
    return [trial.name, kernel, f"{setup:.3f}", f"{index:.3f}", f"{check:.3f}", pools[-1]]


def summarize(raw_dir, output_dir):
    """Rebuild the timing tables from the saved trial logs."""
    raw_dir, output_dir = Path(raw_dir), Path(output_dir)
    rows = [trial_row(raw_dir / str(i), kernel, cap)
            for i, (kernel, cap) in enumerate(TRIALS, 1)]
    output_dir.mkdir(parents=True, exist_ok=True)
    with (output_dir / "runs.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        writer.writerows(rows)
    with (output_dir / "kernel-phases.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["id", "kernel", "solution_setup_s", "index_within_setup_s",
                         "solution_check_s", "challenge_check_pool_s"])
        for trial, kernel, _, status, *_ in rows:
            if status == "accepted" and kernel in COMPARE_CLAIM:
                writer.writerow(solution_phases(raw_dir / trial, kernel))
    with (output_dir / "preparation.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["stage", "wall_s", "user_s", "system_s", "instructions_user", "cycles_user"])
        for stage in ("plan", "pack"):
            trial = raw_dir / stage
            check_cold(trial)
            phase, = read_rows(trial / "phases.tsv")
            group, = read_rows(trial / "group.tsv")
            if phase["stage"] != stage or any(group[k] != "0" for k in ("exit", "swap_peak_bytes", "oom_kills")):
                raise RuntimeError(f"incomplete preparation in {trial}")
            writer.writerow([phase[k] for k in ("stage", "wall_s", "user_s", "system_s")]
                            + read_counters(trial / "perf.tsv"))


def run_preparation(planner, peer_bin_dir, proof, out, cores, perf):
    # Main trials count the checker, so measure each preparation once separately.
    for stage, driver, tool in (("plan", "retention-only", planner),
                                ("pack", "susz-only", peer_bin_dir / "susz")):
        trial = out / stage
        with TemporaryDirectory(dir=out) as tmp:
            work = Path(tmp)
            program = counted_checker(work, tool, perf)
            status = PEERS["run_trial"](
                driver, peer_bin_dir, proof, b"", trial, "cold", cores,
                window_checker=program if stage == "pack" else None,
                window_planner=program if stage == "plan" else None, cold_limit="16G",
            )
            if status != "accepted":
                raise RuntimeError(f"preparation failed in {trial}")
            (work / "perf.tsv").replace(trial / "perf.tsv")


def run(args):
    programs = {
        "pin": args.pin_checker,
        "upstream-tip": args.upstream_tip_checker,
        "upstream-tip-one-worker": args.upstream_tip_checker,
        "windowed": args.window_checker,
        "gruszka": args.peer_bin_dir / "gruszka",
        "gruszka-one-worker": args.peer_bin_dir / "gruszka",
        "nano-lean": args.peer_bin_dir / "nl-fast",
    }
    inputs = {
        "mathlib": args.private_mathlib,
        "challenge": args.prime_challenge,
        "pin": programs["pin"],
        "upstream-tip": programs["upstream-tip"],
        "windowed": programs["windowed"],
        "window-planner": args.window_planner,
        "gruszka": programs["gruszka"],
        "susz": args.peer_bin_dir / "susz",
        "nano-lean": programs["nano-lean"],
    }
    hashes = {name: PEERS["digest"](path) for name, path in inputs.items()}
    if hashes["mathlib"] != PEERS["MATHLIB_SHA256"]:
        raise RuntimeError("mathlib digest differs from the pinned export")
    if hashes["challenge"] != INCREMENTAL["CLAIM_DIGEST"]:
        raise RuntimeError("challenge digest differs from the pinned challenge")
    challenge = args.prime_challenge.read_bytes()

    args.output.mkdir()
    with (args.output / "hashes.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["input", "sha256"])
        writer.writerows(hashes.items())

    for i, (kernel, cap) in enumerate(TRIALS, 1):
        trial = args.output / str(i)
        driver = "con-leche" if kernel in CON_LECHE else kernel
        compare_claim = kernel in COMPARE_CLAIM
        print(f"{i} {kernel} {cap}", flush=True)
        with TemporaryDirectory(dir=args.output) as tmp:
            work = Path(tmp)
            checker = counted_checker(work, programs[kernel], args.perf)
            status = PEERS["run_trial"](
                driver, args.peer_bin_dir, args.private_mathlib, challenge if compare_claim else b"",
                trial, "cold", args.cores, checker,
                window_workers=1 if kernel == "upstream-tip-one-worker" else 4,
                challenge_count=382 if compare_claim else 0,
                window_planner=args.window_planner if kernel == "windowed" else None,
                cold_limit=cap,
            )
            if status == "accepted":
                (work / "perf.tsv").replace(trial / "perf.tsv")
        trial_row(trial, kernel, cap)
        print(f"{i} {kernel} {status}", flush=True)

    run_preparation(args.window_planner, args.peer_bin_dir, args.private_mathlib,
                    args.output, args.cores, args.perf)
    summarize(args.output, args.output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subcommands = parser.add_subparsers(dest="command", required=True)
    bench = subcommands.add_parser("run", help="run the comparison and write the timing tables")
    for name in ("pin_checker", "upstream_tip_checker", "window_checker", "window_planner",
                 "peer_bin_dir", "private_mathlib", "prime_challenge", "output"):
        bench.add_argument(name, type=lambda path: Path(path).resolve())
    bench.add_argument("--cores", default="0-3")
    bench.add_argument("--perf", choices=("user", "sudo"), default="sudo")
    summary = subcommands.add_parser("summarize", help="rebuild runs.tsv from saved trial logs")
    summary.add_argument("raw_dir", type=Path)
    summary.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    if args.command == "run":
        run(args)
    else:
        summarize(args.raw_dir, args.output_dir)


if __name__ == "__main__":
    main()
