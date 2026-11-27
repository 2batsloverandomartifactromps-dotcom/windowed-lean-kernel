# Fresh verification with the optimized Lean runtime

On the 6.33 GB mathlib export, the checker at `2305659` verified all 721,845 declarations and justified `Nat.exists_infinite_primes` against its independent 382-declaration challenge. At 16 workers the median elapsed time fell from **61.2 to 57.1 seconds**, using the same 1,792 MiB hard limit as the previous optimized binary at `fcad2f9`. The four-worker checker retired **10.4% fewer instructions**. Every timed run began with a fresh process. [All cold trials](runs.tsv) · [Input and executable hashes](hashes.tsv)

## Cold mathlib replay under 1,792 MiB

| Physical cores and solution workers | Previous median, s (range) | New median, s (range) | Previous → new CPU, s | Previous → new peak RSS, MiB | Previous → new checker instructions, trillions |
|---|---:|---:|---:|---:|---:|
| 4, cores 0–3 | 116.2 (114.7–117.7) | 104.7 (103.5–105.8) | 352.2 → 321.2 | 1,713.1 → 1,706.7 | 4.188 → 3.752 |
| 16, cores 0–15 | 61.2 (61.1–61.3) | 57.1 (56.9–57.3) | 398.9 → 362.1 | 1,755.9 → 1,784.2 | 4.188 → 3.753 |

Each row represents four runs, ordered new, previous, previous, new. Each rebuilt the retirement plan and started with zero of 1,544,469 private solution-file pages resident. Times include planning and checking. GNU time measures maximum process RSS and sums user and system CPU time. The cgroup also charges filesystem cache. Every run used zero swap and had zero OOM kills. At the tighter **1,728 MiB** limit the new four-worker binary finished in **106.7 s** at **1,715.8 MiB** peak RSS. [Per-stage times](phases.tsv) · [Raw cgroup, verdict and counter logs](trials.tar.gz)

The host was an AMD Ryzen 9 9950X3D. The 16-worker series ran after the builds and proof audits, with the other benchmark groups waiting. The four-worker series shared the host with the independent peer comparison on cores 12–15 and, briefly, the second proof on cores 8–11. Each group used its own input file. The median has two observations per binary and depends on host load. The four extra `four-*` entries in the raw results show an earlier comparison with the runtime and substitution improvements before the packed height was added. [Trial order and CPU affinity](runs.tsv)

The earlier build at `75e8fba` retired 4.863 trillion checking instructions on this export. The new build used 3.752 trillion, about 22.8% below that earlier measurement. [Earlier counters](../2026-11-27/README.md)

## Same four cores against other kernels

All entries used cores 12–15, four workers and a 16 GiB swap-free cgroup, starting cold from byte-identical NDJSON. Windowed and upstream con-leche also checked the independent prime challenge. Gruszka and nano-lean checked the whole solution under their own acceptance policies. Gruszka's time includes packing the file with Susz. Its hardware counter covers the packed checking stage. Susz packed 721,845 declarations into 651,144,060 bytes. Nano-lean reported 739,167 internal declarations with zero cached and zero failed. The table gives the median for the two-run entries. The sequence was con-leche, Windowed, Gruszka, nano-lean, Windowed, con-leche. [Peer revisions and acceptance policies](../../upstream/README.md) · [Measured stages](phases.tsv)

| Checker | Trials | Elapsed, s | Total CPU, s | Peak RSS, GiB | Checker instructions, trillions |
|---|---:|---:|---:|---:|---:|
| Windowed | 2 | 151.0 | 453.9 | 1.69 | 3.752 |
| con-leche `4d39834` | 2 | 129.4 | 483.6 | 4.82 | 5.481 |
| Gruszka with Susz | 1 | 30.4 | 106.0 | 2.40 | 0.421 |
| nano-lean | 1 | 48.4 | 160.4 | 4.99 | 0.392 |

Four-worker Windowed used **64.9% less peak process memory** than upstream con-leche. The elapsed ranges were **149.0–153.0 s** for Windowed and **117.3–141.5 s** for con-leche. In the earlier 1,792 MiB comparison the same upstream, Gruszka and nano-lean executables hit the memory limit. [Earlier capped peer trials](../../upstream/README.md)

### Peer comparison on the larger L3 cache

Linux reports a 96 MiB L3 shared by cores 0–7 and a 32 MiB L3 shared by cores 8–15. To check the sensitivity of the chart to placement, each checker also ran once on cores 0–3 in its own cold 16 GiB cgroup after the other project workloads finished. The executable, proof and acceptance conditions were identical to the preceding table. Each run is a single observation. The two series also differed in background load, so the difference between them cannot be assigned entirely to cache size. [Affinity, elapsed and memory](runs.tsv)

| Checker | Elapsed, s | Total CPU, s | Peak RSS, GiB | Checker instructions, trillions |
|---|---:|---:|---:|---:|
| Windowed | 96.3 | 308.0 | 1.66 | 3.752 |
| con-leche | 105.2 | 402.8 | 4.83 | 5.481 |
| Gruszka with Susz | 14.9 | 48.4 | 2.42 | 0.421 |
| nano-lean | 22.2 | 71.5 | 4.99 | 0.392 |

Windowed finished 9.0 seconds ahead of upstream con-leche on cores 0–3. On cores 12–15, Windowed's median was 21.6 seconds slower. Windowed used about one-third of upstream's peak process memory in both comparisons. [Per-run measurements](runs.tsv)

## Where the time goes

On the full input at 16 workers, reading and retiring proof rows took a median 17.1 s, indexing and marking took 2.1 s, and the declaration checks took 32.4 s. The initial disk planner is timed separately. Reading and retirement run on one thread between parallel batches. [Full run phases](phases.tsv)

In the new executable, a four-worker cycle profile of the 98,954-declaration mathlib prefix put **29.0%** of sampled user cycles in reference counting, object release and allocation, and **30.0%** in expression traversal and structural equality. The profiler recorded 7,640 user-cycle samples at 199 Hz. Attribution is exclusive to the sampled symbol, so inlined operations accrue to their caller. [Groups and exact symbols](profile.tsv) · [Grouping rules](../../upstream/2026-11-27/profile.txt)

Runtime work also differs between evaluators. Windowed builds and releases Lean objects during substitution and reduction. Gruszka and nano-lean can bind an argument by storing it in a closure environment. Their different sharing and memory policies matter too. An earlier experiment on this prefix switched nano-lean's evaluator and session reuse together and measured an eightfold instruction difference within that executable. The present full-input trials measure a **8.9×** checking-stage instruction gap to Gruszka and a **9.6×** gap to nano-lean. [Evaluator comparison and implementation sources](../../upstream/README.md#where-the-time-goes)

## Changes in this build

- A term carries its height up to three in two bits of its existing 64-bit metadata word. This turns repeated tests of children and grandchildren into one field read. Three compiler simplification theorems prove that the cached tests give the structural answers. The internal hash has 31 bits. Structural comparison or exact identity validates possible matches, including equal packed words on unequal terms. The packed-height change alone trimmed the runtime build's checker instructions by **1.67%** on the mathlib prefix and **1.39%** on the kernel proof export. [Component comparisons](components.tsv) · [Kernel proof and implementation](../../../../patches/con-leche.patch)
- Universe substitution directly handles terms bounded by 13 expression occurrences and reuses short level lists when the result equals the reference substitution. Deep shared terms keep the checked memo. Independently of the compiler changes, this reduced instructions on the prefix by **2.9%**. The scanner reads canonical application indices in groups of four or eight digits. It proves the same value and ending position as the reference arithmetic. Parsing and retiring all 112,081,718 rows on one core took **16.57 s** versus **17.83 s** previously, with **6.0% fewer instructions** and **1.1 MiB** more peak RSS. [Component comparisons](components.tsv) · [Scanner](../../../../WindowScan.lean)
- The native build profiles the original pinned `object.cpp` and allocator along with 24 hot generated checker units. ThinLTO lets the compiler inline across their object boundaries. Training uses 10,832 declarations from `Init.Data.List.Lemmas` in separate instrumented and final processes. Both must accept the training export. The ordinary Lake build is available through `make`. [Pinned sources and build](../../../../native_runtime.py) · [Native build driver](../../../../native_checker.py)
- Smaller jobs near the end of a declaration batch reduce the time workers can spend waiting for one another. The kernel checks coverage and ordering of all returned ranges before committing the batch. An experiment that buffered a second complete window alongside the first incurred an OOM kill at 1,792 MiB and was discarded. [Batch checker](../../../../WindowKernel.lean) · [Scheduling trials](trials.tar.gz)

## Additional workloads

The 741,034,271-byte export of `verifyBytes` and `WindowKernel.Certified.acceptsPrefix` checked **39,046 declarations** each time. These four-worker runs used a header-only challenge, a prepared plan and fresh checker processes on cores 8–11. The repeated series used warm input. The 448 MiB trials evicted it before each run, checked zero pages resident, disabled swap, and included the cgroup's file cache in the cap. GNU time reported RSS above 448 MiB on these trials. Process RSS can include shared file-backed pages charged to another cgroup. [Per-run results](proof-export.tsv)

| First window and input | Previous → new elapsed, s | Previous → new RSS, MiB | Previous → new checker instructions, billions |
|---|---:|---:|---:|
| 1,048,576 rows, warm, medians of two | 12.8 → 11.9 | 352.5 → 364.2 | 405.54 → 371.43 |
| 4,194,304 rows, warm, medians of two | 11.9 → 10.8 | 455.4 → 466.2 | 404.69 → 370.63 |
| 4,194,304 rows, cold, hard 448 MiB, one each | 12.5 → 12.5 | 456.0 → 467.4 | — |

The ordinary module graph binary also checked all 54 modules reachable from `Init.Data.Nat.Gcd` in full-refresh mode in a new process with zero reuse. Elapsed time was 1.20 s previous and 1.06 s new, at 148.5 and 156.5 MiB peak RSS. Each is a single observation. [Module graph verdicts and timings](trials.tar.gz)

On the 61.57 GB Alpöge GRH export, the checker verified 1,468,418 solution declarations and justified all five targets in the independent 51,692-declaration challenge. The full replay from the local compressed inputs, including digest checks, two decompression passes and planning, took **19 min 14 s**. The checker process peaked at **8.05 GiB RSS**. The entire cgroup peaked at **10.00 GiB** under a 10 GiB hard cap, with zero swap and zero OOM kills. GNU time and cgroup v2 recorded the exact peaks. The ten-second samples split the cgroup's anonymous memory from file cache. This is one full run on cores 0–15. The November 25 run on an earlier build took 34 min 15 s and used 8.06 GiB peak checker RSS. Its cgroup reached 9.04 GiB under a 16 GiB cap. File-cache charges and host load can differ between runs. [Current GRH replay](grh.log) · [Sampled memory during this run](grh-memory.tsv) · [November 25 replay](../../../../verification.log)

![Sampled checker memory, cgroup memory and live expression IDs during the GRH replay](grh-memory.png)

The lower panel shows the most recently reported count of expression IDs carried across a window boundary. The endpoint is the zero count printed by the checker at the end of the solution. The planner found a maximum of 14,508,309 carried IDs across the 1,065,214,335 expression IDs in this export.

## Proof boundary and reproduction

Lean proved the optimized scanner and expression shortcuts against their reference definitions. Nanoda independently checked **43,362 declarations** for the flat checker, **46,237** for the module graph and **3,107** for shallow traversal bounds. These proof exports overlap. The only permitted axioms were `propext`, `Classical.choice`, and `Quot.sound`. Both binaries passed replay and incremental regressions. The tests cover distinct expressions with the same packed word, mismatched universes and a 32,768-level shared term. The guarantee covers checked declarations and the actual independent challenge bytes. Proving equivalence of the entire streaming solution decoder on arbitrary input remains open. Native execution relies on the compiler, runtime, OS and hardware. [Verification results](verification.log) · [Formal guarantee](../../../../README.md#formal-guarantee)

Build `fcad2f9` with `make optimized` and this version with `make optimized-runtime`. Make the workload by following the mathlib input instructions. The comparison runner requires the pinned input hashes, evicts the private file before every run, applies the cgroup limit and checks the accepted verdict. [Input preparation](../../README.md#reproduce) · [Comparison runner](../../incremental/compare.py) · [Peer runner](../../upstream/compare.py)

```sh
python3 -B benchmarks/mathlib/incremental/compare.py \
  "$before/.lake/build/bin/window-check-pgo" "$before/retention" \
  "$(./window-check --print-path)" "$PWD/retention" \
  "$work/mathlib.ndjson" "$cache/challenge.ndjson" "$work/results-4" \
  --cores 0-3 --workers 4 --cold-limit 1792M --perf sudo
```

For the wide run, change the output directory and use `--cores 0-15 --workers 16`. The reference proof export was produced with `lake env leanexport WindowCheck -- verifyBytes WindowKernel.Certified.acceptsPrefix` in the previous checkout. [Source and binary hashes](hashes.tsv)
