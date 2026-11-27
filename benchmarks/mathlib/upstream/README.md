# Fresh mathlib verification against con-leche

On the same four cores, Windowed took **139.0 s** and current upstream con-leche took **129.3 s** to verify 721,845 mathlib declarations plus the independent prime theorem. Windowed used **1.64 GiB** peak process RSS versus **4.80 GiB** upstream. Its checking stage retired **11.3% fewer instructions**, and planning plus checking consumed **12.8% less CPU time**. The elapsed medians differ by 7.5%. The individual time ranges overlap. [Per-run measurements](2026-11-27/runs.tsv)

| Kernel, 16 GiB limit | End-to-end median | Two runs | CPU seconds, median | Peak RSS, median | Checker instructions |
|---|---:|---:|---:|---:|---:|
| Windowed, shipping | 139.0 s | 123.2–154.8 s | 426.2 | 1.64 GiB | 4.863 trillion |
| con-leche, upstream master [4d39834](https://github.com/leanprover/con-leche/tree/4d3983423b57b7aa127118e1677517e5b40b959e) | 129.3 s | 105.8–152.7 s | 488.8 | 4.80 GiB | 5.481 trillion |
| con-leche, stock project pin [bc66761](https://github.com/leanprover/con-leche/tree/bc6676101c488e21ce71a317b33905534d497e14) | 117.5 s | 113.8–121.1 s | 439.2 | 4.82 GiB | 5.493 trillion |
| Gruszka, including packing | 18.1 s | 15.0–21.2 s | 60.9 | 2.39 GiB | 0.421 trillion |
| nano-lean | 24.3 s | 23.0–25.6 s | 78.0 | 4.99 GiB | 0.392 trillion |

With the whole cgroup limited to **1.75 GiB**, Windowed finished in **166.62 s** at **1.64 GiB** process RSS with zero swap. Linux recorded one OOM kill for each of the other six configurations. Both upstream builds used four workers, and current upstream also ran with one. Gruszka tried one and four checking workers. Nano-lean used four. At a 2 GiB limit, one-worker Gruszka previously completed the same export in 59.32 s. [Capped runs](2026-11-27/runs.tsv) · [Earlier 2 GiB result](../peers/README.md#local-results)

## Where the time goes

**Against con-leche**, reading and indexing the solution took a median **20.8 s** for Windowed and **13.1 s** for upstream. Windowed also spent **7.6 s** on the initial lifetime plan. Checking the solution declarations themselves took **109.6 s** for Windowed and **115.5 s** for upstream. The independent challenge's check pool took about 0.012 s in each. Windowed averaged 3.07 occupied cores across planning and checking, compared with 3.78 upstream, calculated from total CPU time divided by elapsed time. [Kernel phase timings](2026-11-27/kernel-phases.tsv)

This follows the drivers’ different schedules. Windowed reads one window on one thread, checks its declarations in parallel, and releases proof terms before advancing to the next window. Only 4,970,670 of the 107,037,712 expression IDs crossed a boundary between its 104 windows. Upstream uses parallel parsing and makes the entire parsed environment persistent before running one pool over the full export. Its workers reported 99.9% occupancy during both solution checks. Upstream also offers memory-aware scheduling for compiled `.olean` modules, a different input and verification path. [Windowed checking loop](../../../WindowCheck.lean) · [Upstream compare driver](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Driver/CompareJson.lean#L45-L63) · [Upstream check pool](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Driver/CheckPool.lean#L57-L85) · [Module scheduling](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Driver/Cli.lean#L130-L165)

**Against Gruszka and nano-lean**, the checking-stage instruction counts differ by factors of **11.5** and **12.4** respectively. Our solution declaration checks alone took roughly six times Gruszka’s entire conversion and verification. Separate full-input runs measured 73.18 billion instructions for our planner and 34.79 billion for Susz packing. Adding those measurements to the checker medians gives about 4.936 trillion for Windowed and 0.456 trillion for Gruszka, a **10.8× difference** starting from the same raw NDJSON. Nano-lean consumes the NDJSON directly. [Phase counters](2026-11-27/preparation.tsv)

Gruszka keeps shared terms as compact indexed nodes, leaves proof blocks encoded until needed, and allocates intermediate values in worker-local arenas. Its evaluator applies a function by pairing its body with an environment containing the argument. This avoids traversing the body to replace the bound variable at that point. Nano-lean’s default value checker also uses closures. It interns environments, memoizes evaluated values, and can establish equality via object identity or a previously checked pair. [Gruszka terms and values](https://github.com/jasisz/gruszka/blob/39d03331823f084a39323998fb1ee73de374182e/docs/architecture.md#L17-L44) · [Nano-lean evaluation](https://github.com/sdiehl/nano-lean/blob/5cd4a25de7cdd8a5fadde3fec53e41a6a8693138/src/value_checker/eval.rs#L30-L115) · [Nano-lean equality](https://github.com/sdiehl/nano-lean/blob/5cd4a25de7cdd8a5fadde3fec53e41a6a8693138/src/value_checker/conv.rs#L53-L99)

On the 98,954-declaration prefix, **41.8%** of the shipping checker’s sampled user cycles were in reference counting, object release, allocation or allocator free. Expression traversal and structural equality accounted for another **24.5%**. Bound-variable substitution alone was 7.2%, structural expression equality 4.8%, and universe substitution 4.3%. These are exclusive costs from 12,770 samples with zero lost. [Profile, exact symbols and grouping](2026-11-27/profile.txt)

We also changed a single flag in the same nano-lean executable on that prefix. Its default value core took **2.85 s and 47.31 billion instructions** versus **8.58 s and 377.72 billion** with `--term-core`. Both modes accepted all 103,835 of nano-lean’s internal declarations with zero cached and zero failed in each run. The value core used 1.29 GiB median peak RSS against 0.80 GiB for the term core. The flag changes the evaluator and whether workers can reuse session tables across declarations. Those two mechanisms together reduced instructions by a factor of **8.0** in this controlled comparison. Assigning a separate speedup to either mechanism would require another experiment. [Four runs](2026-11-27/nano-cores.tsv) · [Core selection and session reset](https://github.com/sdiehl/nano-lean/blob/5cd4a25de7cdd8a5fadde3fec53e41a6a8693138/src/fast.rs#L261-L310)

Lean erases the proofs of the checker's correctness when compiling the executable. The input proof terms are still data the checker evaluates. A verified implementation can also use compact storage. Con-ron proves that its arena-based Rust checking core refines a Lean model related to con-leche, under its stated assumptions. A bounded, worker-local fast path for substitution with a refinement proof against the existing operation is a concrete experiment suggested by these results. [Lean runtime erasure](https://lean-lang.org/doc/reference/latest/The-Type-System/Propositions/) · [Con-ron refinement and storage](https://github.com/leanprover/con-ron/blob/de06320fcdce1ee999bb7a751725e5840d54c3fe/README.md#L13-L24)

## What each checker verifies

Windowed and both upstream builds check the exported solution and a separately exported 382-declaration challenge. Each must justify the exact name `Nat.exists_infinite_primes`. They use con-leche’s verified declaration rules and built-in pins. The proof boundary of Windowed covers the checked declarations and actual challenge bytes. Its streaming solution decoder still supplies candidate declarations. Equivalence with the reference decoder on every possible solution file remains open. [Challenge comparison](https://github.com/leanprover/con-leche/blob/4d3983423b57b7aa127118e1677517e5b40b959e/ConLeche/Driver/CompareJson.lean#L9-L21) · [Windowed guarantee](../../../README.md#formal-guarantee)

Gruszka and nano-lean check the same full solution under their own acceptance policies. We use the binaries and flags from our previous Arena comparison. Gruszka’s packer saw 721,845 declarations and 107,037,712 expressions. It produced a 651,144,060-byte file for each run. Nano-lean reported 739,167 declarations in its internal representation, zero cached and zero failed. Their timings cover the full export only. Both are compiler profile-guided builds trained on Init. The public Arena time unit normalizes instruction counts, while the seconds here are elapsed local time. [Peer revisions and settings](../peers/README.md#checker-configurations) · [Arena scoring](https://arena.lean-lang.org/#performance)

## Measurement and reproduction

The 16 GiB series ran twice per binary in forward then reverse order. Each memory-limit configuration ran once. Every trial started a fresh process and cgroup with zero swap, the same four physical cores (0–3) on a Ryzen 9 9950X3D, a private disk-backed solution with zero of 1,544,469 pages resident, and a fresh plan or packed output where applicable. Ordinary configuration uses four checking workers. The serial Gruszka test still gives its packer four workers. Wall time includes all stages after decompression. CPU seconds sum user and system time across those stages. RSS is GNU time’s largest process peak across stages and children. The cgroup peak also counts charged file cache. Linux perf counts user-mode events including descendants during the checking stage. Two additional cold runs count the planner and the Susz packer independently. [Measurements](2026-11-27/runs.tsv) · [Phase counters](2026-11-27/preparation.tsv) · [Trial logs](2026-11-27/trials.tar.gz)

This is a shared host. The initial pinned trial overlapped part of the upstream build on separate cores. In the reverse round, an edit to the benchmark shell script made the service exit 2 after the upstream checker had printed its successful verdict. The table uses a complete rerun of that slot. The ranges in the table show how much the two observations per executable varied on this workload.

The shipping executable is the local build at `eda8792`, with benchmark baseline `c071a7c`. The stock pinned binary is byte-identical to the one recorded on November 25. The upstream head binary is a clean build of commit `4d39834`, the November 27 checkout of master. Both upstream builds use Lean 4.36.0 (`611c117`). The head binary accepted and rejected the corresponding upstream comparison smoke fixtures before timing. [Binary and data hashes](2026-11-27/hashes.tsv) · [Pin provenance](../2026-11-25/inputs.log) · [Upstream commit](https://github.com/leanprover/con-leche/commit/4d3983423b57b7aa127118e1677517e5b40b959e)

To repeat, build each upstream executable with `lake build con-leche` in a clean checkout of the revision in the table. Build the windowed project with `make`. Use Linux cgroup v2, systemd user services, GNU time and perf. The local cache holds both pristine binaries. Use the paths below or set `PIN` and `TIP` to your own builds. The checked-in harness verifies the export and challenge digests and successful verdicts, and requires a cgroup OOM kill for any memory-limit result. [Input preparation](../README.md#reproduce) · [Runner](compare.py) · [Timed commands](../peers/trial.sh)

```sh
work=$(mktemp -d /var/tmp/window-comparison.XXXXXXXX)
cache="$HOME/.cache/window-kernel/mathlib-fc4f59e577fe"
upstream="$HOME/.cache/window-kernel/con-leche"
PIN="$upstream/bc6676101c488e21ce71a317b33905534d497e14/con-leche"
TIP="$upstream/4d3983423b57b7aa127118e1677517e5b40b959e/con-leche"
zstd -qdc "$cache/mathlib.ndjson.zst" > "$work/mathlib.ndjson"
python3 -B benchmarks/mathlib/upstream/compare.py run \
  "$PIN" "$TIP" .lake/build/bin/window-check ./retention \
  "$HOME/.cache/window-kernel/arena-8a7d0dce/bin" "$work/mathlib.ndjson" \
  "$cache/challenge.ndjson" "$work/results" --cores 0-3 --perf user
```

On hosts that restrict hardware counters, `--perf sudo` starts perf with elevated privileges, drops the child back to the invoking user and group, and checks its cgroup before executing the binary. To recompute the published tables, extract the trial archive into an empty directory and run `python3 -B benchmarks/mathlib/upstream/compare.py summarize EXTRACTED_DIR OUTPUT_DIR`.

The evaluator comparison and CPU sample use the same 855,289,457-byte prefix as the earlier optimization work. It has 98,954 solution declarations and SHA-256 `bc764c2bb4d68bd9d24903dd077dfe5a75a7747700ae24ee8b05f257b28bbab3`. The shipping CPU profile uses a header-only challenge, a precomputed plan and four workers on cores 8–11. It samples user cycles at 199 Hz and attributes each sample to its executing function. Nano-lean uses four workers on cores 0–3 with pre-read inputs, fresh processes, the same binary, and saved verification disabled in both modes. [Nano-lean harness](nano_cores.py)

```sh
head -c 855289457 "$work/mathlib.ndjson" > "$work/prefix.ndjson"
head -n 1 "$work/prefix.ndjson" > "$work/header.ndjson"
./retention "$work/prefix-plan" 1048576 4194304 < "$work/prefix.ndjson"
ulimit -s 262144
LEAN_NUM_THREADS=4 LEAN_STACK_SIZE_KB=262144 taskset -c 8-11 \
  perf record -F 199 -e cycles:u -o "$work/perf.data" -- \
  .lake/build/bin/window-check "$work/header.ndjson" "$work/prefix.ndjson" "$work/prefix-plan"
python3 -B benchmarks/mathlib/upstream/nano_cores.py \
  "$HOME/.cache/window-kernel/arena-8a7d0dce/bin/nl-fast" "$work/prefix.ndjson" "$work/nano-cores"
```
