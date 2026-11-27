# Fast and low-memory Lean kernels on whole mathlib

The November 27 comparison measures fresh verification with the current Windowed build and two stock con-leche versions, including 1.75 GiB limits and hardware instruction counts. [Current comparison](../upstream/README.md)

The [26 November optimization benchmark](../optimization/README.md) compares the updated windowed checker with the executable measured here.

These runs start with the Arena's Lean 4.36.0 mathlib NDJSON export. Its 6,326,141,213 bytes contain 721,845 declaration records. Each trial requests a full-export check and receives the same four physical cores (logical CPUs 0–3 on a Ryzen 9 9950X3D). The public Arena time column is normalized instruction count. This experiment measures local elapsed time. [Arena workload](https://arena.lean-lang.org/test/mathlib/)

## Local results

All five accepted the export in each of their three pre-read runs. Gruszka finished in a median 13.65 s, including 1.81 s to pack the export. Its checker took a median 11.89 s on the resulting 651,144,060-byte Susz file. The windowed checker took a median 166.20 s end to end, with 4.66 s of planning and 161.54 s of checking. Phase medians are calculated independently of the end-to-end median.

| Checker | End-to-end wall time, median | Observed range | Peak process RSS, median |
|---|---:|---:|---:|
| gruszka | 13.65 s | 13.56–14.70 s | 2.39 GiB |
| nano-lean | 22.36 s | 22.01–26.35 s | 4.99 GiB |
| con-ron | 102.05 s | 93.34–105.81 s | 4.36 GiB |
| Windowed | 166.20 s | 163.52–171.38 s | 1.70 GiB |
| kefir | 266.82 s | 261.14–274.20 s | 2.48 GiB |

**Under a hard 2 GiB limit, gruszka with one checking worker completed in 59.32 s and the windowed checker completed in 202.11 s.** Gruszka used four workers for packing (5.69 s) and one for checking (53.63 s). The windowed run spent 6.68 s planning and 195.43 s checking. Peak process RSS was 1.96 GiB for one-worker gruszka and 1.69 GiB for the windowed checker. Both cgroups reached 2 GiB with zero swap. These are individual cold runs. [Gruszka phases](2026-11-25/cold-gruszka-one-worker/phases.tsv) · [Windowed phases](2026-11-25/cold-windowed/phases.tsv)

At their chart settings, four-worker gruszka, nano-lean, con-ron, and single-threaded kefir each recorded one cgroup OOM kill during checking. Gruszka’s packer finished successfully in both capped attempts. The warm results and cold attempts, including failed phases, are in the [combined TSV](2026-11-25/summary.tsv). [Time and memory chart](2026-11-25/time-and-memory.png)

## Checker configurations

| Checker | Source revision | Local build and run |
|---|---|---|
| gruszka | [39d0333](https://github.com/jasisz/gruszka/tree/39d03331823f084a39323998fb1ee73de374182e) | Rust 1.100.0, Arena profile-guided build, four workers. Each trial packs the raw export with susz 0.4.0 on four workers, without an index. |
| nano-lean | [5cd4a25](https://github.com/sdiehl/nano-lean/tree/5cd4a25de7cdd8a5fadde3fec53e41a6a8693138) | Rust 1.97.1, Arena profile-guided build, `nl-fast -q -j 4`, full export. |
| kefir | [4f69ffb](https://github.com/dmitrykorolev/kefir/tree/4f69ffb45e16033944926a3fe20e5f3a231b580a) | Rust 1.95.0, release with `target-cpu=native`, single-threaded, Arena policy allowing all declared axioms. |
| con-ron | [de06320](https://github.com/leanprover/con-ron/tree/de06320fcdce1ee999bb7a751725e5840d54c3fe) | Rust 1.100.0, locked release build, `--verified --jobs=4`. |
| Windowed | [Kernel](../../../WindowKernel.lean) | Same executable as the earlier mathlib benchmark. Four-core affinity and `LEAN_NUM_THREADS=4`. Fresh plan each time, 4,194,304 lines initially and 1,048,576 thereafter. |

The Rust checker revisions, commands and training data come from the [pinned Arena configurations](https://github.com/leanprover/lean-kernel-arena/tree/8a7d0dceea76dfe6fd7bd7f3a6ea216f6347c6aa/checkers). The gruszka training file and nano-lean training archive were checked against the published SHA-256 digests. [Locally measured executable hashes](2026-11-25/inputs.log)

## Measurement

Each of three warm rounds pre-reads the raw input and rotates checker order. Each trial has a fresh 20 GiB cgroup, zero swap allowance, and its own scratch directory. Wall time is the sum of timed stages. RSS is the highest GNU time peak across those stages. Cgroup memory also includes charged file cache, including intermediate output. Build time and decompressing the common NDJSON input are outside the timing. The host was shared.

Gruszka starts each trial with a fresh Susz conversion. The windowed checker starts with a fresh retention plan. The other checkers consume NDJSON directly. A header-only challenge exercises the windowed CLI with zero additional claims, keeping the timed task focused on full-export checking. Checkers use their respective axiom and verification policies. An acceptance in this experiment is the named implementation’s verdict under those settings.

The cold trials start with zero resident pages of a private, hash-verified copy of the proof. Each receives a hard 2 GiB cgroup limit with swap disabled. Planning, conversion, intermediate files' charged cache, and checker execution all share this limit. A memory-limit outcome requires a positive kernel OOM-kill count. The time of an interrupted attempt measures work before termination. The gruszka follow-up keeps the same four-worker packer and runs the checker with one worker.

## Reproduce on this machine

From the project root, use the saved binaries and compressed export. Choose four physical cores sharing a cache when repeating on another host.

```sh
work=$(mktemp -d)
zstd -dc "$HOME/.cache/window-kernel/mathlib-fc4f59e577fe/mathlib.ndjson.zst" > "$work/mathlib.ndjson"
python3 -B benchmarks/mathlib/peers/run.py \
  "$HOME/.cache/window-kernel/arena-8a7d0dce/bin" "$work/mathlib.ndjson" "$work/results" 0-3
python3 benchmarks/mathlib/peers/collect.py "$work/results" > "$work/summary.tsv"
```

Linux cgroup v2, systemd user services, GNU time, and Python 3.11 or newer are required. The per-trial commands are in [trial.sh](trial.sh). [Runner](run.py) · [Raw trials](2026-11-25/)
