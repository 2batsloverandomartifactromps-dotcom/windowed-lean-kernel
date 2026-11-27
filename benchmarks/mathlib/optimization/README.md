# Windowed kernel optimization on whole mathlib

This benchmark checks all 721,845 declarations in the pinned 6,326,141,213-byte Lean 4.36 mathlib export. The old and new binaries use the same con-leche revision, declaration rules, planner, plan format and four physical cores. A separate replay uses an independently exported theorem statement. [Inputs and executable hashes](2026-11-26/inputs.log) · [Proof and peer benchmark](../peers/README.md)

| Input and limit | Checker | Wall time | CPU time | Peak process RSS |
|---|---|---:|---:|---:|
| Cold, 2 GiB | [Original](2026-11-26/before-cold/phases.tsv) | 317.98 s | 824.08 s | 1.695 GiB |
| Cold, 2 GiB | [Optimized](2026-11-26/shipped-cold/phases.tsv) | 207.04 s | 595.18 s | 1.637 GiB |
| Cold, 2 GiB | [Gruszka, one checking worker](2026-11-26/peer-cold/phases.tsv) | 70.71 s | 72.95 s | 1.980 GiB |
| Pre-read | [Original](2026-11-26/before-warm/phases.tsv) | 188.77 s | 514.26 s | 1.672 GiB |
| Pre-read | [Optimized](2026-11-26/shipped-warm/phases.tsv) | 192.96 s | 580.46 s | 1.676 GiB |
| Pre-read | [Gruszka, four checking workers](2026-11-26/peer-warm/phases.tsv) | 24.41 s | 85.06 s | 2.397 GiB |

Times include planning or Susz packing. CPU time sums user and system time across threads. The cold trials began at zero resident proof pages and completed under the hard cap with zero swap and zero OOM kills. For the windowed checker, cold elapsed time fell 34.9%, CPU time fell 27.8% and peak RSS fell 3.4%. The pre-read result was 2.2% slower and used 4 MiB more peak RSS. Every cell is a single run on a shared host. File residency during pre-read runs and machine load varied. The original checker’s cold result on the preceding day was 202.11 seconds. [Combined data](2026-11-26/summary.tsv) · [Earlier benchmark](../peers/README.md)

With three solution workers and the independent 382-declaration challenge, the checker justified `Nat.exists_infinite_primes` in 209.21 seconds including planning, at 1.624 GiB process RSS under the same cold 2 GiB cap. The small challenge check used up to four workers. [Verdict](2026-11-26/three-cold-claim/checker.log) · [Timings](2026-11-26/three-cold-claim/phases.tsv)

A separate counter run measured 622.80 billion user-mode instructions for the original and 613.28 billion for the optimized checker, 1.5% fewer. Each checked the same 855,289,457-byte prefix of 12 windows and accepted 98,954 declarations with a header-only challenge. On this smaller input the checker-reported peak RSS fell from 0.59 to 0.34 GiB. The prefix had its own retention plan. Counting started after planning. This comparison isolates executed instructions from differences in CPU frequency and scheduling delays. [Original counters](2026-11-26/prefix-counters/before.log) · [Optimized counters](2026-11-26/prefix-counters/finished.log)

## Where the time went

A 30-second CPU profile of the original checker attributed 22.16% of sampled cycles to the reference-count decrement slow path. Universe substitution accounted for 7.51% and bound-variable substitution for 5.91%, exclusive of time in their callees. Allocation and destruction also appear among the hottest functions. Sampling a portion of a run gives an approximate CPU breakdown. [Profile](2026-11-26/profile.txt)

On the optimized cold four-worker replay, reading, parsing and retiring terms took 37.53 seconds. Building the index and marking the retained environment took 3.92 seconds. The declaration-checking phase took 155.42 seconds elapsed, about 78% of the 198.26-second checker process. Planning was a separate 8.78 seconds. [Phase log](2026-11-26/shipped-cold/checker.log) · [GNU time measurements](2026-11-26/shipped-cold/phases.tsv)

Gruszka uses normalization by evaluation. Its workers represent pending substitutions with closures and allocate values in worker-local arenas. Our checker uses con-leche’s verified term operations, which can walk and rebuild a term during substitution. Our profile points to substitution as a target for further optimization. The contribution of each design difference to the gap remains unmeasured. [Gruszka architecture at the benchmark revision](https://github.com/jasisz/gruszka/blob/39d03331823f084a39323998fb1ee73de374182e/docs/architecture.md)

## What changed

- A bounded pool claims blocks of 16 declarations. Every result carries evidence of which range passed. The coordinator verifies complete range coverage before advancing the certified environment. [WindowKernel.lean](../../../WindowKernel.lean)
- One pass creates the entries shared by the lookup index and the ordered environment. The one-shot CLI marks the environment lists persistent between worker batches. Their contents live through the challenge comparison. At EOF the checker drops the solution lookup index. [WindowKernel.lean](../../../WindowKernel.lean) · [WindowCheck.lean](../../../WindowCheck.lean)
- Each sparse page covers 256 expression IDs. A bitmask identifies live IDs, and their expressions occupy a compact array in ID order. Deleting the last ID frees the page. The parser reads up to 4 MiB per call and carries unfinished records across reads. A single large record can exceed 4 MiB. [LiveRoots.lean](../../../LiveRoots.lean) · [WindowCheck.lean](../../../WindowCheck.lean)
- The checker finishes each window before decoding the next. In a separate A/B build, reading one window ahead increased cold time from 147.05 to 192.01 seconds, CPU from 446.84 to 646.91 seconds, and peak RSS from 1.65 to 1.76 GiB. The pre-read trial showed the same direction for all three metrics. Both paths used four checking workers. [Sequential trial](2026-11-26/overlap-trial/single-cold/phases.tsv) · [Read-ahead trial](2026-11-26/overlap-trial/ahead-cold/phases.tsv)

## Verification

Nanoda independently checked 40,670 declarations in the export of the checker proofs, including the new parallel entry point, with the three-axiom allowlist used by the original audit. Eleven replay cases cover valid claims, invalid proofs, bad plans, read boundaries, long records, and truncation. A differential test compares the packed lookup table against a plain hash map through insertion, replacement, eviction and reuse. The theorem covers the declaration checks and the independently parsed challenge. Equivalence of the streaming solution reader to the reference parser on every byte sequence remains open. [Audit](2026-11-26/audit.log) · [Regressions](2026-11-26/regression.log) · [Formal guarantee](../../../README.md#formal-guarantee)

## Reproduction

The like-for-like trials use a header-only challenge. A separate three-worker cold trial also justifies an independently supplied 382-declaration challenge. Each trial builds a fresh plan with 4,194,304 rows in the first window and 1,048,576 rows thereafter. The runner takes a private decompressed input. Cold trials evict it and verify zero resident pages before starting a fresh 2 GiB cgroup with swap disabled. Pre-read trials use a 20 GiB cgroup. GNU time measures both stages. Process RSS is the higher stage peak. The cgroup also accounts for charged filesystem cache. [Runner](run.py) · [Trial commands](../peers/trial.sh)

```sh
export PATH="$PWD/.lake/toolchain/bin:$PATH"
make test
./audit-kernel.sh
work=$(mktemp -d)
zstd -dc "$HOME/.cache/window-kernel/mathlib-fc4f59e577fe/mathlib.ndjson.zst" > "$work/mathlib.ndjson"
python3 -B benchmarks/mathlib/optimization/run.py \
  "$HOME/.cache/window-kernel/optimization-2026-11-26/window-check-before" \
  "$PWD/.lake/build/bin/window-check" "$work/mathlib.ndjson" \
  "$HOME/.cache/window-kernel/mathlib-fc4f59e577fe/challenge.ndjson" "$work/results" 0-3
```
