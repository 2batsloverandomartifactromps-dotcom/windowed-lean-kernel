# First-pass Lean verification

Four new worker processes checked the entire 6.33 GB mathlib export with empty verification caches. They each checked 721,845 solution declarations and 382 independent challenge declarations, justified `Nat.exists_infinite_primes`, and returned zero reused declarations.

| First request, prepared plan | Previous | Shipping checker | Change |
|---|---:|---:|---:|
| Elapsed time | 219.3 s | 175.7 s | 19.9% lower |
| CPU time | 629.1 s | 541.6 s | 13.9% lower |
| Peak process RSS | 1,757.3 MiB | 1,747.7 MiB | 0.5% lower |
| Bytes read by the worker | 12.733 GB | 6.367 GB | 50.0% lower |

These are medians of two trials per executable, in previous/shipping/shipping/previous order, on four physical cores (0–3). The previous worker elapsed times were 210.04 and 228.51 s. The shipping worker took 176.78 and 174.63 s. One request ran from native process startup through shutdown in each fresh 2 GiB cgroup. The harness hashed and evicted a private solution file before timing, and confirmed zero resident pages. Its on-disk snapshot was new for each request. All four trials completed with zero swap and zero OOM kills. Byte counts come from Linux process I/O accounting and include reads served from the file cache. The host was shared. [Per-run timings](2026-11-27/worker.tsv) · [Process I/O counters](2026-11-27/worker-io.tsv)

An empty worker must preserve the exact bytes behind its certificate to support later cache hits. On regular plan files, it now writes each raw read to a private, unlinked snapshot and hands those same bytes to the parser. It captures the actual bytes of each retirement plan as the checker consumes it in window order. The worker publishes the snapshot and certificate only after successful verification and flushing both files. A newline synthesized for parsing the final row never enters the snapshot. A failed prefix comparison uses the snapshot it already captured, and streaming plan producers retain their existing read order. [Snapshot implementation and proof](../../../WindowInputs.lean)

Lean’s `WindowInputs.modelTee_capture` proves that the bytes recorded during any successful modeled trace equal the concatenation of exactly the chunks returned to the consumer, including short reads and EOF. A worker regression seeds through a named pipe, repeats against a regular file with identical bytes, and checks truncation, extra bytes, and recovery. [Differential tests](../../../test_incremental.py)

Before streaming snapshot capture was enabled, an exploratory pair of cold worker seeds took 271.24 s for the previous build and 322.28 s for the structural optimizations alone. Both still read the complete temporary copy. The paired shipping comparison above measures the completed path.

## One-shot verification

The comparison starts at commit `6f95781`. The kernel and parser optimizations are in `a34b4d7`, and `eda8792` also streams the first resident check into its snapshot. In this whole-export comparison, each process checked all 721,845 solution declarations in the pinned 6.33 GB mathlib export and all 382 declarations in the independent challenge. Every run justified `Nat.exists_infinite_primes`. The lifetime planner and input bytes were identical. [Per-run measurements](2026-11-27/cold.tsv) · [Input identities](2026-11-27/inputs.tsv)

| Whole mathlib, four workers | Previous | Optimized | Change |
|---|---:|---:|---:|
| End-to-end wall time | 255.16 s | 241.91 s | 5.2% lower |
| Checker user instructions | 5.2661 trillion | 4.8626 trillion | 7.7% fewer |
| Planner and checker CPU time | 646.55 s | 650.58 s | 0.6% higher |
| Peak process RSS | 1,657.8 MiB | 1,710.3 MiB | 52.5 MiB higher |

The table uses two runs of each build in previous/optimized/optimized/previous order on physical cores 0–3 of an AMD Ryzen 9 9950X3D. End-to-end wall time adds planning and checking. CPU time sums user and system time across both stages. Peak RSS is the larger stage peak. Every trial began with zero of 1,544,469 private solution-file pages resident and ran in a fresh 2 GiB cgroup with zero swap and zero OOM kills. File cache counted toward the limit. Retired instructions count the checking stage and its workers. This first series used the native four-worker default with the optional window phase log disabled. The final executable comparison below explicitly forwarded the thread and profiling settings through perf.

The host was shared. The previous wall times were 183.68 and 326.63 s, and the optimized times were 203.61 and 280.21 s. Even the identical planner varied from 6.18 to 25.20 s. The two instruction counts for each build agreed within 0.01%. The elapsed medians describe these observations and have considerably more uncertainty than the instruction counts.

### Shipping executable at 1,792 MiB

The final local executable and the previous release also checked the entire export under a hard **1.75 GiB** cgroup limit, with zero swap and zero OOM kills. These four trials used the same planner, a separate private cold solution file, four workers on cores 8–11, and shipping/previous/previous/shipping order. Both checking stages included the independent prime challenge. [Per-run limits, counters and verdicts](2026-11-27/cold.tsv)

| Cold one-shot at 1.75 GiB | Previous | Shipping checker |
|---|---:|---:|
| End-to-end wall time | 235.9 s | 216.1 s |
| Planner and checker CPU time | 683.9 s | 605.2 s |
| Checker user instructions | 5.2661 trillion | 4.8626 trillion |
| Peak process RSS | 1,696.1 MiB | 1,687.6 MiB |

## Independent workloads and memory limits

On the 855 MB prefix, the previous and optimized checkers took median wall times of 24.60 and 22.00 s. CPU time fell from 69.73 to 63.27 s and median peak RSS increased from 346.6 to 354.9 MiB. These were four runs per build with an already prepared plan, warm proof-file pages, a header-only challenge and 98,954 freshly verified declarations. The CPU affinity was 4–7 and the build order was A/B/B/A/B/A/A/B. Earlier prefix trials used cores 0–3. [Prefix measurements](2026-11-27/prefix.tsv)

The standard-library `Init.Data.Nat.Gcd` graph checked 54 compiled modules with zero cache hits. On cores 4–7, four new processes per build in the same balanced order took median wall times of 2.66 and 2.25 s. Median CPU times were 2.74 and 2.72 s. Median RSS rose from 139.6 to 157.2 MiB. Filesystem cache for the module files was uncontrolled. The raw table also records the earlier 0–3 core trials. [Worker measurements](2026-11-27/worker.tsv) · [Checked modules](2026-11-27/modules.json)

An eight-worker trial under 2 GiB took 280.09 s and reached 1,741.5 MiB process RSS. It shared the host and CPU affinity with other work. Four workers remain the default. For a peer reference on the same raw export, Gruszka took 128.42 s, including its four-thread packing stage, and reached 2,006.8 MiB RSS with one checking worker. Gruszka applied its own verification policy. The windowed checker also justified the independently exported theorem. [All cold trials](2026-11-27/cold.tsv) · [Peer policies and previous chart](../peers/README.md)

## Why fresh checking spent so much CPU time

On the previous build, 14.9% of sampled user cycles landed in reference-count decrements, 7.5% in small-object allocation, and 6.9% in the allocator’s free function. Term substitution and frozen-environment lookups were the next substantial checker costs. These are self samples from the 98,954-declaration prefix. [CPU profile](2026-11-27/profile.txt)

The new substitution and scope walks evaluate shallow shared subtrees directly. Lean proves that a skipped memo lookup covers at most 13 expression occurrences, counting each use of a shared child. Structural equality has a bound of four on its left subtree. Deeper shared pairs retain proof-bearing memo entries. Equality holds its first two entries inline, then promotes to a hash table. An 800-level regression test checks separately allocated equal DAGs and rejects an unequal pair whose complete cached words collide. [Traversal bounds](../../../WindowMemoBounds.lean) · [Shared-expression regression](../../../test_shared_expr.lean)

A frozen-environment lookup now checks its visibility bound while it still borrows the bucket entry. A presence check can finish without copying out the constant. Literal checks reuse flags proved equivalent to their required name lookups. Ordinary theorem jobs check the type, proof, and name guards, then discard the job result without allocating a temporary updated environment. Lean proves these optimized paths agree with the reference operations, including error results for the theorem job. [Pinned implementation and proofs](../../../patches/con-leche.patch)

The reader compares four-byte application keys as words, with a proof that the result implies exact byte agreement. It keeps the fresh buffer when an input record spans reads. It joins the split record and scans following records in place. On this export, 1,440 of 1,572 reads had a split record. Those fresh buffers contained 44,078 bytes up to the split rows’ terminating newlines and **5,783,337,274** bytes after them. In an isolated parser-only pair, reading the full export took 42.95 s before and 41.30 s after, with 736,216 and 736,148 KiB peak RSS. The chunk proof accounts for the original byte position of parse errors. [Input layout](2026-11-27/chunks.tsv) · [Scanner and handoff](../../../WindowCheck.lean) · [Malformed-input fixtures](../../../test_replay.py)

The original prefix took 590.37 billion user instructions. Changing only the last compound layer of the substitution and scope walks took 565.30 billion. Directly evaluating the last two took 559.80 billion. Two other policies illustrate the cost of choosing the wrong memo granularity. A single-entry substitution cache took 598.03 billion instructions, and memoizing at alternating depths took 921.42 billion. [Isolated and combined experiments](2026-11-27/experiments.tsv)

A candidate stored the shallow-child predicate in a reserved bit of the existing eight-byte expression word. Lean proved that it preserved the hash, variable bounds and universe flag. On full mathlib, the structural and packed versions retired 4.86254 and 4.86466 trillion instructions. Median elapsed times were 307.77 and 363.15 s, and median CPU times were 770.37 and 872.64 s, on cores 8–11. The release uses the structural predicate. The measured candidate is recorded in the local Git tag `bench/first-pass-packed-2026-11-27`. [Packed-bit trials](2026-11-27/cold.tsv)

## Verification scope

The native checker uses the pinned con-leche declaration rules. Nanoda independently rechecked the proof terms and their transitive dependencies for acceptance, exact prefix reuse, the optimized lookup and expression operations, scanner and snapshot byte handling, graph traversal, and the bounds on direct recursion. The proof exports permit `propext`, `Classical.choice` and `Quot.sound`. The upstream trust-surface gate found 25 compiler escapes in seven allowlisted files and zero outside. The new code introduces no trusted primitive. [Test and audit results](2026-11-27/verification.log) · [Audit roots](../../../audit-kernel.sh)

The challenge receipt proves a statement about the actual challenge bytes and the declarations the kernel checked, under con-leche’s model assumptions. The solution reader supplies candidate declarations. Equivalence with Lean’s export decoder on every possible solution input remains open. The trace proofs model successful reads and writes, and native execution relies on the operating system, compiler, runtime and hardware. [Formal guarantee](../../../README.md#formal-guarantee)

## Reproduction

Run from the project root with the pinned Lean toolchain on the path. Build the previous checkout at `6f95781` and this checkout with `make`. The comparison accepts paths to both builds’ ordinary executables. The commands below assume `BEFORE` is the previous checkout and that the pinned Arena export and independent challenge are available locally. Use a private disk-backed copy of the solution for the cold trials. [Input preparation](../README.md) · [Input and binary identities](2026-11-27/inputs.tsv)

```sh
export PATH="$PWD/.lake/toolchain/bin:$PATH"
make test
./audit-kernel.sh
work=$(mktemp -d /var/tmp/window-first-pass.XXXXXXXX)
cache="$HOME/.cache/window-kernel/mathlib-fc4f59e577fe"
zstd -dc "$cache/mathlib.ndjson.zst" > "$work/mathlib.ndjson"
python3 -B benchmarks/mathlib/incremental/compare.py \
  "$BEFORE/.lake/build/bin/window-check" "$BEFORE/retention" \
  .lake/build/bin/window-check ./retention "$work/mathlib.ndjson" \
  "$cache/challenge.ndjson" "$work/compare" --cores 0-3 --perf user
```

The comparison uses Linux cgroup v2, user systemd services, GNU time, and Linux perf. If hardware counters require elevated access, use `--perf sudo` on a machine configured for that option. The checker runs with the invoking user and group inside the timed cgroup. Use `--cold-limit 1792M --cores 8-11` for the tighter cap. Putting the shipping pair first reproduces the shipping/previous/previous/shipping order. Omitting `--perf` measures elapsed time, CPU time, and memory with the ordinary checker invocation. [Comparison harness](../incremental/compare.py)

For the native incremental worker’s first request, prepare the lifetime plan once. The export worker takes an on-disk snapshot and starts with zero verified declarations. The graph command checks every module in the pinned toolchain’s import closure. The harness validates all 54 module names and verifies zero reuse. [First-request harness](worker.py) · [Module names](2026-11-27/modules.json)

```sh
./retention "$work/plan" 1048576 4194304 < "$work/mathlib.ndjson"
systemd-run --user --wait --pipe -p MemoryMax=2G -p MemorySwapMax=0 \
  -p LimitSTACK=1073741824 taskset -c 0-3 python3 -B \
  "$PWD/benchmarks/mathlib/first-pass/worker.py" "$PWD/.lake/build/bin/window-check" \
  "$work/seed" export "$work/mathlib.ndjson" "$work/plan" "$cache/challenge.ndjson"
systemd-run --user --wait --pipe -p MemoryMax=2G -p MemorySwapMax=0 \
  -p LimitSTACK=1073741824 taskset -c 4-7 python3 -B \
  "$PWD/benchmarks/mathlib/first-pass/worker.py" "$PWD/.lake/build/bin/window-graph" \
  "$work/graph" graph "$(lean --print-prefix)/lib/lean"
```
