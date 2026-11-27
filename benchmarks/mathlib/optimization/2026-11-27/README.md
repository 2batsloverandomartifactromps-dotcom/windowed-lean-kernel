# Fresh verification with the optimized kernel

The checker verified all 721,845 solution declarations in the 6,326,141,213-byte mathlib export, then justified `Nat.exists_infinite_primes` against the independent 382-declaration challenge. At a hard **1,792 MiB** limit, the optimized executable used **13.9% fewer checker instructions** than the previous release, with **10.1% lower median elapsed time** in the final four-run series. Median peak process RSS grew **32.1 MiB** (1.9%). The tuned binary is selected by `./window-check` and the flat cache worker after `make optimized`. [Per-run measurements](runs.tsv) · [Input and executable hashes](hashes.tsv)

## Full mathlib under 1,792 MiB

| Checker | Elapsed median, s | Elapsed range, s | CPU median, s | Peak RSS median, GiB | Checker instructions, trillions |
|---|---:|---:|---:|---:|---:|
| Previous release | 122.3 | 121.6–122.9 | 381.9 | 1.629 | 4.863 |
| Optimized | 109.9 | 108.9–110.8 | 344.2 | 1.661 | 4.188 |

The final series ran optimized, previous, previous, optimized on physical cores 0–3 of an AMD Ryzen 9 9950X3D after the other project workloads had finished. Each run started a new verifier process, built a new retention plan, and began with zero of 1,544,469 private solution-file pages resident. Swap use and OOM kills were zero. Elapsed time includes planning and checking. CPU time sums user and system time. RSS is the maximum process RSS measured by GNU time. The cgroup also charges filesystem cache. The instruction counts cover checking, including its parser and all workers. [Trial logs](trials.tar.gz)

The host is shared. In an earlier series that overlapped other project work on separate cores, previous/optimized medians were **139.0/140.3 s** and checker counts were 4.863/4.188 trillion. The ordinary portable build took **115.3 s** and retired **4.535 trillion** checker instructions in a separate capped trial. At **1,728 MiB**, the previous and optimized builds both finished with zero swap on cores 4–7. Their observed times were 152.7 and 135.1 seconds. [Cold runs and caps](runs.tsv) · [Kernel phase timings](phases.tsv)

### Worker scaling at the same memory limit

| Solution workers | Physical cores | Optimized elapsed, s | Peak RSS, GiB |
|---:|---|---:|---:|
| 4 | 8–11 | 143.84 | 1.683 |
| 8 | 8–15 | 94.64 | 1.717 |
| 12 | 4–15 | 68.22 | 1.716 |
| 16 | 0–15 | 60.68, 60.58 | 1.731, 1.714 |

At 16 workers the previous release finished in **66.79 s** at **1.725 GiB** RSS, between the two optimized trials. These three runs each started cold under 1,792 MiB and used zero swap. The independent challenge uses a separate four-worker pool in every configuration. The command for the fastest observed setting is `LEAN_NUM_THREADS=16 ./window-check CHALLENGE.ndjson SOLUTION.ndjson PLAN_DIR`. [Trial logs and limits](runs.tsv)

## Comparison with other kernels

Each checker started from the same private solution file with zero pages resident, on cores 0–3 with a **16 GiB** cgroup cap and zero swap allowance. The same con-leche and Arena executables were used as in the previous comparison. Gruszka and nano-lean check the solution under their respective policies. Windowed and con-leche additionally check the independently supplied theorem. Gruszka elapsed time includes Susz packing. Its hardware counter covers checking the packed file. The peer runs and Windowed runs took place at different points in this benchmarking session. [Checker versions and settings](../../upstream/README.md) · [Raw measurements](runs.tsv)

| Checker | Elapsed median, s | Elapsed range, s | CPU median, s | Peak RSS median, GiB | Checker instructions, trillions |
|---|---:|---:|---:|---:|---:|
| Optimized | 123.1 | 116.0–130.1 | 368.8 | 1.664 | 4.188 |
| con-leche `4d39834` | 113.2 | 109.6–116.8 | 425.8 | 4.810 | 5.482 |
| Gruszka including packing | 17.4 | 16.8–18.0 | 52.7 | 2.407 | 0.421 |
| nano-lean | 24.7 | 24.4–25.1 | 80.4 | 4.995 | 0.392 |

A profile of this optimized binary on the 98,954-declaration prefix still attributed **43.7%** of sampled user cycles to reference counting, release and allocation, and **25.3%** to expression traversal and structural equality. These are exclusive cycle samples, weighted by period, across four workers. Perf recorded 8,848 samples and zero lost at 199 Hz. The previous comparison measured the effect of closures and verification-session reuse by switching between nano-lean's two evaluation modes. [Current profile](profile.tsv) · [Profiling categories and evaluator comparison](../../upstream/README.md#where-the-time-goes)

## Where the savings came from

- The retained-expression planner reads canonical application records directly from its input buffer. Its median on the warm full export fell from **3.795 to 2.890 s** and from **73.18 to 50.67 billion** user instructions. All 104 plan files and the size manifest matched byte for byte. The Lean scanner packs a decimal result into one machine word and appends applications whose children may be carried across a window boundary. These parsing paths have equivalence proofs. Parsing and retiring the full export, measured on one core without declaration checking, fell from **27.215 to 24.050 s** and **303.39 to 237.73 billion** instructions. [Component timings and counters](components.tsv) · [Lean scanner](../../../../WindowScan.lean) · [Planner](../../../../retention.cpp)
- The type checker bypasses memo-table work for simple terms and reflexive equality. At an application it can reuse the previously inferred argument type when a bounded comparison proves that it equals the instantiated domain. Both inference grades share a constant's type only at a checked universe arity. Unfolding reuses the definition already found by the visibility check, and reverse substitution reads the innermost argument directly. The independent audit includes the simulation, arity, equality, unfolding and substitution proofs. [Verification results](verification.log) · [Kernel changes](../../../../patches/con-leche.patch)
- The native build uses a separate 10,832-declaration standard-library export of `Init.Data.List.Lemmas` to train branch counts. Lean's pinned Clang 23.1.1 recompiles the hot Lean-generated C objects with those counts and ThinLTO. The final executable contains the same verified logical checks. The training data contains no saved verification results consumed by the checker. [Build instructions](../../../../README.md#reproduce) · [Training input hash](hashes.tsv)

## Other inputs and memory sensitivity

A separate 707 MiB export of the proofs of `verifyBytes` and `WindowKernel.Certified.acceptsPrefix` checked **39,046 declarations** on cores 12–15. Each new process read prewarmed input with a prepared plan. With a 4,194,304-row first window, median wall time fell **13.96 to 12.24 s** and user instructions fell **457.58 to 404.75 billion**. Median RSS rose **424.7 to 469.4 MiB**. Both binaries also finished with that plan in cold, swap-free **448 MiB** cgroups on cores 4–7. [Proof export runs](checker-proofs.tsv) · [Capped proof export runs](checker-proofs-limit.tsv)

With the planner's ordinary **1,048,576-row first window**, median RSS on that export was **345.1 MiB previous and 354.7 MiB optimized**. Elapsed medians were **15.98 and 15.45 s**. Changing when the first window ends changes how many proof terms and declarations coexist. The 4,194,304-row first window used in the mathlib benchmark is an explicit planner argument. The 54-module `Init.Data.Nat.Gcd` dependency closure also passed in four fresh processes with zero module reuse. [Default-plan proof export](checker-proofs-default.tsv) · [Compiled-module runs](modules.tsv)

Applying the compiler profile to the previous algorithm also raised peak RSS on the large-first-window proof export. An immediate allocator purge recovered 5–9 MiB in separate tests, with system CPU time rising from 0.33–0.63 s to 3.13 s. The release uses the allocator defaults. [Build variants](proof-export-variants.tsv) · [Allocator runs](allocator.tsv)

## Proof boundary and reproduction

Both local builds use Lean 4.36.0 (`611c117`) and the project’s pinned con-leche source (`bc66761`) with the audited patch. Nanoda independently checked **43,229** declarations for the flat checker proofs, **46,222** for the module graph and **3,107** for the traversal bounds. The exports overlap. They use the existing allowlist of `propext`, `Classical.choice`, and `Quot.sound`. Both native builds passed the replay and incremental regressions. The verified specification covers the checked declarations and the actual independent challenge bytes. Equivalence of the complete streaming solution decoder with the reference decoder on arbitrary bytes is still open. Native execution relies on the compiler and runtime. [Audit and regressions](verification.log) · [Formal guarantee](../../../../README.md#formal-guarantee)

Build the previous checkout at `75e8fba` with `make`, and build this checkout with `make optimized`. Use the pinned mathlib and challenge files and a private decompressed solution. The existing runner validates both inputs, enforces the cap, counts retired instructions, and requires a successful theorem justification. [Input preparation](../../README.md#reproduce) · [Runner](../../incremental/compare.py)

```sh
python3 -B benchmarks/mathlib/incremental/compare.py \
  "$before/.lake/build/bin/window-check" "$before/retention" \
  "$(./window-check --print-path)" "$PWD/retention" \
  "$work/mathlib.ndjson" "$cache/challenge.ndjson" "$work/results" \
  --cores 0-3 --cold-limit 1792M --perf sudo
```

To regenerate the second proof input, run `lake env leanexport WindowCheck -- verifyBytes WindowKernel.Certified.acceptsPrefix`. Its input digest is in the hash table. The first line supplies the header-only challenge for that experiment.
