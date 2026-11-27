# Whole-mathlib kernel benchmark

The [26 November optimization benchmark](optimization/README.md) compares the updated windowed checker with the executable measured here.

The [four-core peer comparison](peers/README.md) measures gruszka, nano-lean, con-ron, kefir and the windowed checker on the same proof export, including a cold 2 GiB trial for each.

Every timed run checks the full Lean 4.36.0 mathlib export in verified mode. Both checkers then justify `Nat.exists_infinite_primes`, the statement that there is a prime at least as large as any given natural number. [Claim.lean](Claim.lean) imports the definition of primality and states the claim independently. [Arena workload](https://arena.lean-lang.org/test/mathlib/) · [Pinned workload definition](https://github.com/leanprover/lean-kernel-arena/blob/8a7d0dceea76dfe6fd7bd7f3a6ea216f6347c6aa/tests/mathlib.yaml)

## Results for 25 November 2026

The two implementations accepted 721,845 solution declarations and justified the independent 382-declaration challenge on an AMD Ryzen 9 9950X3D. The solution SHA-256 matched the Arena’s published hash. The main comparison used 65.7% less peak process memory and took 2.96 times as long with the windowed checker. [Input hashes and machine details](2026-11-25/inputs.log) · [Raw timings](2026-11-25/runs.tsv) · [Cgroup memory](2026-11-25/memory.tsv)

| Implementation and rows per subsequent window | Trials | Median wall time | Observed time range | Median peak RSS | Median cgroup peak |
|---|---:|---:|---:|---:|---:|
| Upstream con-leche | 3 | 40.24 s | 38.15–48.04 s | 5.07 GiB | 5.08 GiB |
| Windowed, 1,048,576 | 3 | 119.10 s | 116.49–135.24 s | 1.74 GiB | 1.72 GiB |
| Windowed, 262,144 | 1 | 173.37 s | — | 1.72 GiB | 1.70 GiB |
| Windowed, 4,194,304 | 1 | 103.56 s | — | 2.22 GiB | 2.21 GiB |

The table uses warm input files. The host was shared. A one-core inspection of the prelude overlapped part of the first pair of trials. Generating the export from cached mathlib build artifacts separately took 281.46 s and peaked at 12.36 GiB RSS. The resulting file contains 112,081,718 lines and 6,326,141,213 bytes. [Export measurement](2026-11-25/export.tsv)

**The full check also passed under a hard 2 GiB memory limit from cold input files.** It took 114.80 s, comprising 5.01 s of planning and 109.79 s of checking. The checker peaked at 1.77 GiB RSS. The entire cgroup, including charged file cache, reached 2,147,483,648 bytes and used zero swap. Linux reported zero resident pages for both files at the start. [Cold input measurement](2026-11-25/cold-2GiB/inputs.log) · [Phase timings](2026-11-25/cold-2GiB/runs.tsv) · [Cgroup measurement](2026-11-25/cold-2GiB/memory.tsv) · [Accepted declarations](2026-11-25/cold-2GiB/1-1M.log)

## Reproduce

Run these commands from the project root on a Linux host with systemd user services, cgroup v2 memory accounting, GNU time and the Lean 4.36.0 toolchain. Choose a fresh working directory with space for the checkout, compiled library and 6.33 GB uncompressed export.

```sh
export PATH="$PWD/.lake/toolchain/bin:$PATH"
make
(cd .lake/packages/con-leche && lake build con-leche)
work=$(mktemp -d)
git clone --quiet --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4 "$work/mathlib"
(
  cd "$work/mathlib" || exit 1
  test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842 &&
    lake exe cache get &&
    lake env leanexport Mathlib > "$work/mathlib.ndjson"
)
benchmarks/mathlib/run.sh "$work/mathlib" "$work/mathlib.ndjson" "$work/results"
```

The runner records input and executable hashes, a phase-by-phase TSV, per-trial cgroup measurements, and a checker log for each trial. It runs one checker at a time and verifies the success message for the named theorem on every run. The main comparison uses three trials per implementation and alternates their order. Two further trials measure sensitivity to window size.

On this export the `Empty` inductive record is line 3,178,940. With the original uniform 1,048,576-line windows, the checker synthesized `Empty` in the first window and then rejected the explicit record as a duplicate. A separate check using con-leche’s parser and declaration equality confirmed that the two declarations agree. All completed windowed trials start with 4,194,304 lines to include that declaration in prelude preparation. The following windows contain 262,144, 1,048,576, or 4,194,304 lines. The planner accepts the optional first-window length as its third argument. The Lean checker executable is identical across the preflight and measured runs. [Preflight checker log](preflight/1-default.log) · [Declaration comparison](preflight/empty-comparison.log)

Each warm trial pre-reads the input files, then starts a fresh 20 GiB cgroup with swap disabled. Both checkers have 16 solution workers. The windowed checker uses up to four workers for the small claim. For windowed runs, elapsed time includes creating a fresh retention plan. Process peak RSS is the larger of the planner and checker peaks. The cgroup peak measures the entire trial, including charged file cache and planner scratch pages. Warm shared input pages may already be charged elsewhere. Downloading, exporting, pre-reading, and building the claim are outside the timed phases.

The last trial creates private copies of the two input files, records their SHA-256 digests, evicts their cached pages, and checks page residency with Linux `mincore`. It runs the planner and checker in the same 2 GiB cgroup with swap disabled. Its output goes into `cold-2GiB`. [Cold-cache harness](cold-cap.py)

The verified export and the independent challenge are cached on the benchmark machine in `~/.cache/window-kernel/mathlib-fc4f59e577fe/`. To replay the result from the project root using the existing binaries and inputs:

```sh
(
  set -euo pipefail
  cache="$HOME/.cache/window-kernel/mathlib-fc4f59e577fe"
  work=$(mktemp -d)
  trap 'rm -rf -- "$work"' EXIT
  ulimit -s 262144
  export LEAN_NUM_THREADS=16 LEAN_STACK_SIZE_KB=262144
  zstd -dc "$cache/mathlib.ndjson.zst" | ./retention "$work/plan" 1048576 4194304
  zstd -dc "$cache/mathlib.ndjson.zst" |
    .lake/build/bin/window-check "$cache/challenge.ndjson" /dev/stdin "$work/plan"
)
```
