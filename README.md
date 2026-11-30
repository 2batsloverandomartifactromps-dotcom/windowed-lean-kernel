# Windowed Lean kernel checker

This project verifies Lean declaration exports and compiled module dependency graphs. It checked Alpöge’s published Lean proof of RH and GRH for Dirichlet L-functions against the independent five-statement Mathlib challenge. It reads the 61.57 GB solution as a stream. Both passes use the same compressed download. The checker uses con-leche’s verified declaration rules. Andrew Sutherland publishes both inputs and their hashes. [con-leche source](https://github.com/leanprover/con-leche/tree/bc6676101c488e21ce71a317b33905534d497e14) · [Verification files](https://math.mit.edu/~drew/grh/)

## Measured result

On the 6.33 GB mathlib export, the optimized checker completed cold first verification in a median **104.7 seconds on four physical cores** and **57.1 seconds on 16**. The previous optimized binary took 116.2 and 61.2 seconds in matched runs. Both had a hard 1,792 MiB limit with zero swap. The new checker retired **10.4% fewer instructions** and used 6.5 MiB less median peak process memory on four cores and 28.4 MiB more on 16. Every run checked all 721,845 declarations and justified the independently exported prime theorem. [Current benchmarks and peer comparison](benchmarks/mathlib/optimization/2026-11-27-runtime/README.md) · [Previous release](benchmarks/mathlib/optimization/2026-11-27/README.md)

In the earlier resident-worker benchmark, a worker starting with an empty cache verified all 721,845 declarations in a median 175.7 seconds, down from 219.3 seconds. It read the solution once and used 9.6 MiB less peak process memory. The incremental benchmark also covers edits to a compiled dependency graph. [First-pass measurements](benchmarks/mathlib/first-pass/README.md) · [Incremental measurements](benchmarks/mathlib/incremental/README.md) · [Previous optimization](benchmarks/mathlib/optimization/README.md) · [Current upstream and fast checkers](benchmarks/mathlib/upstream/README.md) · [Earlier peer comparison](benchmarks/mathlib/peers/README.md)

The November 27 build checked all **1,468,418 declarations** in the GRH solution and justified all five targets in the independent 51,692-declaration challenge. The full run from the cached compressed inputs, including digest checks, planning and two decompression passes, took **19 minutes 14 seconds**. Peak checker RSS was **8.05 GiB** and the whole job peaked at **10.00 GiB** under a 10 GiB cgroup limit with zero swap. An earlier build completed the same input in 34 minutes 15 seconds on November 25. It used 8.06 GiB peak checker RSS and reached 9.04 GiB for the whole job under a 16 GiB limit. [Current GRH replay](benchmarks/mathlib/optimization/2026-11-27-runtime/grh.log) · [Memory over time](benchmarks/mathlib/optimization/2026-11-27-runtime/grh-memory.png) · [Earlier verification](verification.log)

Of 1,065,214,335 expression IDs, 35,609,075 crossed a window boundary. At the busiest boundary the parser retained 14,508,309 lookup entries. The plan used about 274 MiB of disk. GNU time measured 379 MiB peak RSS for the planner executable in a separate pass that produced byte-identical plans.

The con-leche patch records this project's modifications to the pinned upstream sources. The upstream license accompanies the patch. The revision map connects the original IDs recorded in benchmark logs and reproduction commands to their public commits. [Upstream license](patches/LICENSE.con-leche) · [Benchmark revision map](benchmarks/revisions.tsv)

## Reproduce

In this workspace the pinned compiler is available with `export PATH="$PWD/.lake/toolchain/bin:$PATH"`. The built checker and planner can replay the proof directly.

For a fresh build on 64-bit Linux, use the Lean toolchain in `lean-toolchain`, Git, a C++20 compiler, Make, flock, curl, zstd, GNU time, and Python 3. `make` applies the source patch to the dependency revision in the Lake manifest. `make prepare` performs that step before a direct `lake build`. The preparation step checks the Git blob identities and preserves local edits.

```sh
make
make test
./replay-grh.sh "$HOME/.cache/window-kernel/grh"
```

On the official Lean 4.36.0 x86-64 Linux distribution, build the fastest measured executable with the commands below. The first build uses Python 3.11+, curl, tar, zstd and dpkg-deb to fetch the pinned Lean and mimalloc sources, the release's LLVM SDK, and development headers. It retains 23 MiB of build inputs under `.lake`. The executable runs independently of those files.

```sh
make optimized-runtime
./window-check --print-path
```

The native build trains on a separate export of `Init.Data.List.Lemmas`. Clang 23.1.1 and ThinLTO compile the hot checker modules together with the original Lean allocator and object runtime. The build verifies the archive digests, checks the extracted files against a pinned digest, and verifies the training input in both native builds before publishing the executable. Its branch counts guide code generation. Every fresh proof goes through the kernel. [Build inputs and source pins](native_runtime.py)

`make optimized` reuses the prepared runtime sources on this machine. On a checkout without them, it builds a checker-only profile using a host Clang, its compiler-rt profiling runtime, and the matching llvm-profdata. `PROFILE_CLANG` and `LLVM_PROFDATA` select those tools. The launcher, flat cache worker, and GRH replay use the optimized executable for the current Lake build. A new Lake build selects the portable executable until the next optimization.

The script checks the compressed and uncompressed SHA-256 digests of both files. It caches the two downloads and removes its temporary challenge, last-use plan, and scratch files after the run. Allow about 10 GB of free disk for downloads and working files, plus space for the Lean toolchain and build. To reproduce the whole-job memory limit on a systemd host with a user manager and cgroup v2, run the built project with

```sh
systemd-run --user --wait --pipe -p MemoryMax=10G -p MemorySwapMax=0 \
  -p LimitSTACK=1073741824 "$PWD/replay-grh.sh" "$HOME/.cache/window-kernel/grh"
```

## Incremental verification

After building with `make`, run the following commands on a solution export, its retirement plan, and an independently supplied challenge. Each `verify` invocation starts a client. The first starts the local worker automatically.

```sh
./retention plan 1048576 4194304 < solution.ndjson
./window-cache verify challenge.ndjson solution.ndjson plan
./window-cache verify challenge.ndjson solution.ndjson plan
./window-cache verify --full-refresh challenge.ndjson solution.ndjson plan
./window-cache stop
```

Pass `-` in place of the solution path to read it from client stdin. A pipe is spooled to disk while the request runs. An identical solution reuses all its checked declarations. The worker compares the supplied solution bytes, window sizes, and retirement data against its own snapshot. An exact-repeat challenge of up to 1 MiB can also reuse its checked receipt. A changed challenge goes through the independent challenge checker.

For an edited solution, regenerate the plan. By default the worker keeps one certificate at the end of the penultimate window. If the prefix and its retirement plans match, the worker resumes the retained parser and certificate at the boundary and type-checks the suffix. When the boundary plan changes, it can rebuild parser tables for a prefix of up to 128 MiB using the new plan. Larger incompatible prefixes, edits before the checkpoint, or a missing literal newline at a reused boundary trigger a full check. Choose a stable earlier boundary with `--checkpoint-windows N` when repeatedly editing a larger suffix. A large, explicitly earlier checkpoint retains its parser objects across a longer suffix. Smaller windows give finer checkpoint granularity. The client reports the number of solution declarations reused and checked.

The worker keeps the certificate in its own process with one retained parser checkpoint where needed. Use `--checkpoint-windows 0` to keep only whole-solution reuse and release intermediate parser state. With regular retirement-plan files, the first verification writes the exact solution chunks and plan bytes to two private snapshots as it checks them. Later requests read the unlinked, read-only snapshots when comparing a proposed hit. The operating system releases them when the worker exits. An edited input can temporarily require space for both snapshots. The default per-project session directory is under `/var/tmp`. To choose a disk with more space, pass `--session-dir /path/to/private-dir` before `verify` or `stop`. The worker stops after 15 minutes idle. Set `WINDOW_CACHE_IDLE_SECONDS=0` before starting it to keep it alive until stopped. Stopping, rebuilding the executable, or restarting the machine causes the next request to start fresh. Concurrent clients share one worker and their requests run in sequence.

`WindowKernel.Extension.acceptsAppend` proves that extending a certified prefix with a checked batch accepts their exact concatenation under the reference checker. `WindowByteCompare.modelCompare_sound` proves exact prefix equality, length, and the requested end-of-file conditions for the comparison loop that reads the snapshots, under the finite byte-stream model. Actual reads and unlinked file handles rely on the operating system. The model guarantee for the challenge is indexed by its actual bytes. `WindowInputs.modelTee_capture` proves byte-for-byte agreement between the consumer and snapshot for each successful modeled sequence of reads. [Kernel proofs](WindowKernel.lean) · [Streaming comparison proof](WindowByteCompare.lean) · [Incremental benchmark](benchmarks/mathlib/incremental/README.md)

### Module dependency graphs

For a Lean project with compiled modules, use the module graph command. Pass search directories in their lookup order, including the Lean library when the project imports it.

```sh
./window-cache graph MyProject.Main --search-path .lake/build/lib/lean --search-path "$(lean --print-prefix)/lib/lean"
./window-cache graph MyProject.Main --search-path .lake/build/lib/lean --search-path "$(lean --print-prefix)/lib/lean" --full-refresh
```

The worker reads the current imports and checks every node in the reachable graph. A change to a module file or its resolution marks that module and its importers for fresh kernel checks. An unchanged sibling can reuse its earlier checks. Each proposed hit also requires exact equality of the current imported context and the module's own declarations, including the loaded theorem bodies. A directory comparison, a scheduler decision, or a saved status line cannot create the Lean certificate. The worker reports the names of the modules it checked and reused.

The resident table admits up to 64 modules. Its default budget is 2,000,000 estimated machine words in total and 250,000 per module, charged for declarations, proof terms and scalar payloads. Set `WINDOW_GRAPH_CACHE_WORDS=8000000` before starting a graph session to set both word limits to eight million. Restart the session to change the budget. Oversized modules use the streaming checker, and evicted modules are checked again on their next use. A session keeps one worker at a time. Switching between `graph` and `verify` starts the corresponding worker and releases the previous one. Use a separate session directory if both caches should stay live. The client flag `--cache-words 8000000` applies that budget to the current session and admits `Init.Prelude` on the pinned toolchain.

`WindowGraph.checkAllOfPath_models` proves that successful graph validation and the worker traversal on the current snapshot give each module a model and that the models agree on shared names. This applies even when the scheduler offers a stale memo or an incomplete ordering. This is the node-level reuse pattern used by dbt State, with the cache hit justified by equality of Lean kernel inputs. [Verified traversal](WindowGraph.lean) · [Runnable diamond](examples/module-diamond/README.md) · [dbt State](https://docs.getdbt.com/docs/deploy/dbt-state-about)

## What stays in memory

1. The planner scans the NDJSON in windows of 1,048,576 lines. It records the final window that uses each expression ID referenced across a boundary. It groups these uses on disk and reduces one group at a time.
2. The checker reads up to 4 MiB at a time and carries a partial record across reads. It uses con-leche’s scanner and declaration builders. Recent expression IDs occupy an array. Older IDs occupy sparse 256-ID pages with a bit per possible ID and one expression reference per live ID. A lookup of an evicted ID fails. Expression IDs are consecutive and can never be rebound. Removing a lookup entry allows Lean’s reference counting to reclaim the term when its final parent also releases it.
3. Workers claim blocks of 16 declarations and switch to blocks of four near the end of each batch. Each block runs the verified checks against the prefix visible at each declaration. The kernel checks that the returned ranges cover the batch. The index and ordered environment share installed constants and projection tables. A successful batch contributes checked types, transparent definition bodies, and inductive and reduction information to the index. The checker releases the batch’s declaration records and their opaque proof bodies. Later input references and shared subterms can keep a body alive.
4. At EOF, the checker releases the solution lookup index and compares the independent challenge with the accumulated solution environment. A missing theorem, a mismatched statement, an unjustified axiom, or an invalid proof prevents acceptance.

The checker finishes each window before decoding the next one. `LEAN_NUM_THREADS` sets the solution worker count and defaults to four. `WINDOW_PROFILE=1` reports the time spent reading and retiring terms, building the index, and checking declarations.

The current implementation retains the name and universe tables and the declaration environment throughout solution replay. Its memory also includes the largest active type-checking computations, the parser window, and the allocator. An expression-ID count measures lookup entries. The size of their reachable term graphs is reflected in the measured peak RSS.

## Formal guarantee

`WindowKernel.Certified.history` carries an erased Lean proof that the cumulative state comes from a successful reference fold. `WindowKernel.extend` and the worker-pool entry point `WindowKernel.checkPreparedIO` establish this invariant after each batch. The proof uses con-leche’s `jobs_run_from` theorem, including visibility for inductive blocks. The compiled state holds the environment and index without retaining the proof history.

`verifyBytes` in `WindowCheck.lean` returns a `Receipt` indexed by the actual challenge bytes. Its `sound` field says that con-leche’s reference parser accepts those bytes and their declarations have a model in any set theory satisfying con-leche’s assumptions. Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for `verifyBytes` and `WindowKernel.challenge_model`. The set-theory interface is an explicit hypothesis of the model theorem.

To inspect the axioms or replay the export and graph checker proofs against their imports, run

```sh
printf 'import WindowCheck\nimport WindowGraph\n#print axioms verifyBytes\n#print axioms WindowKernel.challenge_model\n#print axioms WindowGraph.checkAllOfPath_models\n' | lake env lean --stdin
(
  ulimit -s 262144
  export LEAN_STACK_SIZE_KB=262144 LEAN_NUM_THREADS=1
  lake env leanchecker --verbose WindowKernel
  lake env leanchecker --verbose WindowCheck
  lake env leanchecker --verbose WindowGraph
)
```

The solution parser and lifetime planner supply candidate declarations to the verified fold. The mathematical guarantee follows from checking these declarations against the independently parsed challenge. Equivalence of the custom solution parser to the stock parser on every possible input is a separate property. Execution relies on the Lean compiler, runtime, operating system, and hardware. Resource exhaustion yields no successful receipt.

### Independent audit of the checker

Run `./audit-kernel.sh` to export the checker’s proof terms and replay them with nanoda, an independent Rust implementation of Lean's kernel. The export audit covers the batch and prefix-extension proofs, scanner, chunk and snapshot byte handling, packed expression height, equality, substitution, environment lookups, theorem jobs, byte comparison, and challenge receipts. The graph audit covers module acceptance, traversal coverage, and agreement of models on shared names. A third audit checks the bounds on shallow expression traversal. Nanoda permits only `propext`, `Classical.choice`, and `Quot.sound` in these proof exports. [Nanoda source](https://github.com/ammkrn/nanoda_lib) · [Current audit results](benchmarks/mathlib/optimization/2026-11-27-runtime/verification.log)

On 25 November 2026 the exported checker and its proofs occupied 739,798,278 bytes (SHA-256 `700dd1dce7ada69e191cfe9e1697e008b7af455b1bb4cb05fb52e3b912e8dfa7`). In a separate local comparison, the windowed checker and the pinned upstream con-leche both checked this file and justified the same `Nat.add_comm` challenge. The windowed checker used 391,120 KiB peak RSS and took 12.44 seconds, plus 0.53 seconds and 59,412 KiB for the preceding planner process. Upstream used 1,173,536 KiB and took 3.33 seconds. These were single runs with warm input files, 16 solution workers, the default window size, and GNU time measuring each process.

## Scope

The solution reader supports the dense expression IDs of the published 3.1.0 export, and prepares the built-in prelude from the first window. Other exports can require a different declaration order. The command starts from an elaborated proof export. A source rebuild and tactic execution are separate workflows.
