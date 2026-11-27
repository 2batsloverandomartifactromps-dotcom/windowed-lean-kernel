# Incremental Lean verification on whole mathlib and module graphs

We measured repeated checks of a 6.33 GB Lean 4.36.0 mathlib export and edits to a compiled Lean project. An incremental request reuses a Lean certificate from a live local worker. Separate CLI processes share that worker. A worker restart starts with an empty cache. Both inputs support `--full-refresh`. [Usage and proof statements](../../../README.md#incremental-verification) · [Input and executable identities](2026-11-27/inputs.tsv)

## Whole-export incremental checks

| Request | Solution declarations checked | Reused | Elapsed | CPU time | Peak worker RSS |
|---|---:|---:|---:|---:|---:|
| First verification | 721,845 | 0 | 158.99 s | 469.81 s | 1.685 GiB |
| Identical solution, plan and challenge | 0 | 721,845 | 6.94 s | 1.50 s | 1.666 GiB |
| Append one theorem and check its independent statement | 10,176 | 711,670 | 12.89 s | 8.08 s | 1.694 GiB |
| Full refresh of the same appended input | 721,846 | 0 | 153.08 s | 475.21 s | 1.693 GiB |

The unchanged request ran **22.9× faster** than the first verification. It spent 1.50 CPU seconds comparing inputs and reused the receipt for the 382-declaration challenge. Appending the theorem ran **11.9× faster** than a full refresh of exactly those bytes. Both paths justified the new theorem. The append kept the certificate for the first 103 of 104 windows and rechecked the final window. Its peak RSS was 1.1 MiB above the full refresh. The entire worker trial fit a hard 2 GiB cgroup with zero swap and zero OOM events. [Per-request data](2026-11-27/resident.tsv) · [Cgroup counters](2026-11-27/resident-cgroup.json)

The inputs were the 721,845-declaration Arena export, the independently exported `Nat.exists_infinite_primes` statement and, for the edit, a 590-byte addition proving `∀ P : Prop, P → P`. The identity theorem uses only its own new expression IDs, so extending the last window preserves the existing retirement decisions. The benchmark supplied prepared plans and used one native worker for all four requests, including the forced full check. The public CLI also replaces the worker on a full refresh. Filesystem cache was uncontrolled for this series. Worker CPU time sums user and system time across four Lean threads. RSS high-water marks were reset for each request. Cgroup memory includes charged file cache. [Benchmark harness](resident.py)

## Module dependency graphs

The compiled fixture contains a common base, six branches of four modules, and a root importing all six leaves. Each of its 26 modules contributes eight theorems. The edit changes a proof body in `Bench.B0D2` while preserving its statement. A fresh CLI process submits each request. Fixture compilation is outside the timed region. [Graph harness](graph.py)

| Request | Modules checked | Reused | Elapsed |
|---|---:|---:|---:|
| First check | 26 | 0 | 0.090 s |
| Unchanged graph | 0 | 26 | 0.042 s |
| Branch proof edit | 3 | 23 | 0.040 s |
| Full refresh | 26 | 0 | 0.071 s |

The edit rechecked exactly `Bench.B0D2`, its immediate importer `Bench.B0D3`, and `Bench.Root`. The other 23 modules reused their checks. These elapsed times each come from a single request on a small fixture. [Timings and module names](2026-11-27/graph.tsv)

The scheduler follows imports and invalidates reverse dependents. The graph checker still reads the current modules and validates their interfaces. Each reusable certificate is indexed by its exact imported context and its filled declarations, including theorem bodies. The proved traversal covers every module reachable from the root even when given stale candidates. This corresponds to the changed-node and downstream selection used by incremental graph compilers. [Graph theorem](../../../WindowGraph.lean) · [dbt state selection](https://docs.getdbt.com/reference/node-selection/methods#state)

The real `Init.Core` import graph contains six standard-library modules on the pinned toolchain. Each budget was tested in three fresh workers, with a seed and a repeat in each. Budget order rotated between trials. Times and RSS are medians. They include loading the current files and validating the graph and its interfaces.

| Resident word budget | Request | Checked | Reused | Elapsed | Peak worker RSS |
|---|---|---:|---:|---:|---:|
| Default | seed | 6 | 0 | 0.238 s | 136.4 MiB |
| Default | repeat | 6 | 0 | 0.224 s | 145.9 MiB |
| 8,000,000 | seed | 6 | 0 | 0.343 s | 134.9 MiB |
| 8,000,000 | repeat | 4 | 2 | 0.287 s | 146.8 MiB |
| 32,000,000 | seed | 6 | 0 | 0.338 s | 135.3 MiB |
| 32,000,000 | repeat | 0 | 6 | 0.200 s | 146.3 MiB |

The default budget of 250,000 estimated words per module and two million total streamed every module in this graph. `--cache-words` raises both limits. At eight million words the repeat reused two checks and took longer than streaming all six. At 32 million it reused all six and finished in a median 0.200 s. For `Init.Prelude` alone, eight million words admitted its certificate and the next request reused it. [Standard-library measurements](2026-11-27/stdlib.tsv) · [Harness](stdlib.py) · [Prelude budget changes through the CLI](2026-11-27/prelude-budget.tsv)

## Fresh checks and peer comparison

| Fresh build | Runs | Elapsed, median | Observed elapsed range | CPU time, median | Peak process RSS, median |
|---|---:|---:|---:|---:|---:|
| Previous windowed checker | 2 | 152.50 s | 147.97–157.03 s | 453.88 s | 1.652 GiB |
| Release windowed checker | 2 | 151.98 s | 151.87–152.08 s | 450.57 s | 1.673 GiB |
| Gruszka, one checking worker | 1 | 70.23 s | one run | 70.49 s | 1.980 GiB |

The four comparison trials ran in baseline/release/release/baseline order, with the resident benchmark between the first baseline and release. The release median elapsed time was 0.3% lower, CPU time was 0.7% lower, and peak RSS was 1.3% higher. Three earlier cold controls of the same previous build spanned 139.53–167.75 s. Timing varied on the shared host. All four paired checks and the peer completed with zero swap and zero OOM kills.

Each fresh trial started with zero resident pages of a private copy of the input. The planner or packer and checker shared a fresh 2 GiB cgroup with swap disabled and CPUs 0–3 of an AMD Ryzen 9 9950X3D. End-to-end time is the sum of timed stages. Process RSS is the larger stage peak, and CPU time is summed over both. The windowed builds also justified the independent prime theorem. Gruszka packed the same NDJSON with four threads, then checked the export with one worker under its own verification policy. The peer benchmark has the four-worker results and the measurements for nano-lean, con-ron and kefir. [Per-trial data](2026-11-27/cold.tsv) · [Peer configurations and earlier chart](../peers/README.md)

Across the paired release runs, the kernel spent 120.0 s on declaration checks, 21.9 s reading and retiring expressions, and 2.0 s preparing the index and environment (medians). Declaration checks accounted for 83% of those instrumented phases. The earlier CPU profile identified reference-count updates and term substitution as frequent costs. [Release phase timings](2026-11-27/kernel-phases.tsv) · [Earlier profile and kernel comparison](../optimization/README.md#where-the-time-went)

On an 855,289,457-byte, 98,954-declaration prefix, two hardware-counter trials per build measured 613.21 billion retired user instructions for the previous checker and 590.30 billion for the release, a 3.7% reduction. The release skips identity universe substitutions and recognizes canonical application rows on a proved parser path. A tested substitution hash-table variant used 624.00 billion instructions and was discarded. These counters exclude planning and include a header-only challenge. [Prefix counters](2026-11-27/prefix.tsv)

The lifetime planner now scans blocks and batches its writes. On the full 112,081,718-row export, its isolated A/B/B/A wall times were 6.17 s, 3.57 s, 3.56 s and 4.54 s. The four runs produced byte-identical window sizes and retirement data for all 104 windows. [Planner measurements](2026-11-27/planner.tsv)

## Verification and reproduction

Nanoda independently checked 41,475 declarations reachable from the export-checking proofs and 46,150 from the module-graph proofs. The bundles overlap. Both audits permitted only `propext`, `Classical.choice` and `Quot.sound`. They cover prefix extension, the modeled byte comparator, exact challenge-receipt reuse, scanner and universe-substitution optimizations, and all-node coverage on a validated filesystem snapshot. The OS supplies the actual reads. The solution reader feeds candidate declarations to the proved checker. Full equivalence of that reader with Lean’s export decoder for arbitrary inputs remains open. [Audit and test results](2026-11-27/verification.log) · [Audit roots and allowlist](../../../audit-kernel.sh)

From the project root, the following commands build both checkers and reproduce the compiled graph and standard-library trials. Both output directories must be new.

```sh
export PATH="$PWD/.lake/toolchain/bin:$PATH"
make test
./audit-kernel.sh
python3 -B benchmarks/mathlib/incremental/graph.py /var/tmp/window-graph-results
python3 -B benchmarks/mathlib/incremental/stdlib.py /var/tmp/window-stdlib-results
```

To compare admission budgets on the installed standard library, run each graph command twice. Changing the budget starts a fresh worker.

```sh
lib="$(lean --print-prefix)/lib/lean"
./window-cache graph Init.Core --search-path "$lib"
./window-cache graph Init.Core --search-path "$lib"
./window-cache graph Init.Core --search-path "$lib" --cache-words 8000000
./window-cache graph Init.Core --search-path "$lib" --cache-words 8000000
./window-cache stop
```

For whole mathlib, use a private, disk-backed scratch directory with space for the original proof, the appended proof, and both worker snapshots. The measured machine already held the pinned compressed input and independent challenge in its benchmark cache. To obtain those inputs on another machine, follow the mathlib benchmark setup. [Input preparation](../README.md)

```sh
work=$(mktemp -d /var/tmp/window-bench.XXXXXXXX)
cache="$HOME/.cache/window-kernel/mathlib-fc4f59e577fe"
zstd -dc "$cache/mathlib.ndjson.zst" > "$work/mathlib.ndjson"
./retention "$work/plan" 1048576 4194304 < "$work/mathlib.ndjson"
systemd-run --user --wait --pipe -p MemoryMax=2G -p MemorySwapMax=0 \
  -p LimitSTACK=1073741824 taskset -c 0-3 python3 -B \
  "$PWD/benchmarks/mathlib/incremental/resident.py" \
  "$PWD/.lake/build/bin/window-check" "$work/mathlib.ndjson" "$work/plan" \
  "$cache/challenge.ndjson" "$work/resident"
```

For a cold comparison, build the baseline checker and planner at the baseline source revision in the input table. Pass those executables and the release build to the paired runner. It evicts the private proof file before each trial, verifies residency and checks the named verdict.

```sh
python3 -B benchmarks/mathlib/incremental/compare.py \
  /path/to/baseline/window-check /path/to/baseline/retention \
  "$PWD/.lake/build/bin/window-check" "$PWD/retention" "$work/mathlib.ndjson" \
  "$cache/challenge.ndjson" "$work/paired"
```
