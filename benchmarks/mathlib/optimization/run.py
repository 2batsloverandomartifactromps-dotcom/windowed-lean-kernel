"""Compare the original checker with the optimized checker on the same private export."""
from pathlib import Path
import runpy
import sys

PEERS = runpy.run_path(str(Path(__file__).resolve().parents[1] / "peers" / "run.py"))


def main(before, after, proof, challenge, out, cores):
    digest = PEERS["digest"]
    if digest(proof) != PEERS["MATHLIB_SHA256"]:
        raise ValueError("the export does not match the Arena mathlib input")
    out.mkdir()
    with proof.open("rb") as file:
        header = file.readline()
    with (out / "inputs.log").open("w") as log:
        for file in (before, after, proof, challenge):
            print(digest(file), file, file=log)
        print(f"CPU affinity {cores}", file=log)
    # run_trial pre-reads the warm input and verifies zero resident pages
    # before each cold start. Supply a private input file for cold eviction.
    for mode in ("warm", "cold"):
        for name, exe in (("before", before), ("shipped", after)):
            trial = out / f"{name}-{mode}"
            print(trial.name, flush=True)
            print(PEERS["run_trial"]("windowed", exe.parent, proof, header, trial,
                                     mode, cores, exe), flush=True)
    trial = out / "three-cold-claim"
    print(trial.name, flush=True)
    verdict = PEERS["run_trial"]("windowed", after.parent, proof, challenge.read_bytes(),
                                 trial, "cold", cores, after, window_workers=3, challenge_count=382)
    if verdict != "accepted" or "justified axiom Nat.exists_infinite_primes" not in (trial / "checker.log").read_text():
        raise RuntimeError("independent prime theorem was not justified")
    print(verdict, flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 7:
        sys.exit("usage: run.py BEFORE AFTER PRIVATE_MATHLIB.ndjson CHALLENGE.ndjson NEW_RESULTS CPU_LIST")
    main(*(Path(arg).resolve() for arg in sys.argv[1:6]), sys.argv[6])
