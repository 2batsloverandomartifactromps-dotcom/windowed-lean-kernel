#!/usr/bin/env bash
# One checker, starting from NDJSON, in a fresh cgroup created by run.py.
set -eu
kernel=$1 bin=$2 input=$3 scratch=$4 out=$5
project=$(cd -- "$(dirname -- "$0")/../../.." && pwd)
export LEAN_NUM_THREADS="${WINDOW_BENCH_WORKERS:-4}" LEAN_STACK_SIZE_KB=262144
ulimit -s 262144
cg=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
on_exit() {
    local status=$?
    printf 'exit\tmemory_peak_bytes\tswap_peak_bytes\toom_kills\n' > "$out/group.tsv"
    printf '%s\t%s\t%s\t%s\n' "$status" "$(<"$cg/memory.peak")" \
        "$(<"$cg/memory.swap.peak")" "$(awk '$1 == "oom_kill" {print $2}' "$cg/memory.events")" >> "$out/group.tsv"
}
trap on_exit EXIT
measure() {
    local stage=$1 status=0
    shift
    /usr/bin/time -q -o "$scratch/time" -f '%e\t%U\t%S\t%M\t%I\t%O' \
        "$@" >> "$out/checker.log" 2>&1 || status=$?
    printf '%s\t%s\t%s\n' "$stage" "$(cat "$scratch/time")" "$status" >> "$out/phases.tsv"
    return "$status"
}
printf 'stage\twall_s\tuser_s\tsystem_s\tpeak_rss_KiB\tfs_inputs\tfs_outputs\texit\n' > "$out/phases.tsv"
case "$kernel" in
    gruszka|gruszka-one-worker|susz-only)
        workers=4
        if [[ "$kernel" == gruszka-one-worker ]]; then workers=1; fi
        packer="$bin/susz"
        if [[ "$kernel" == susz-only ]]; then packer=${6:-$packer}; fi
        measure pack "$packer" pack --no-index --threads 4 "$input" "$scratch/proof.susz"
        wc -c < "$scratch/proof.susz" > "$out/susz-size"
        if [[ "$kernel" == susz-only ]]; then exit 0; fi
        measure check "${6:-$bin/gruszka}" "$scratch/proof.susz" "$workers"
        grep -Fxq accepted "$out/checker.log"
        ;;
    nano-lean)
        measure check "${6:-$bin/nl-fast}" -q -j 4 "$input"
        ;;
    con-leche)
        measure check "${6:-$bin/con-leche}" --verified --jobs="$LEAN_NUM_THREADS" \
            --compare "$scratch/challenge.ndjson" "$input"
        grep -Fq '721845 declarations accepted' "$out/checker.log"
        grep -Fq 'accepted 382 declarations' "$out/checker.log"
        grep -Fxq 'con-leche: axiom Nat.exists_infinite_primes justified by the solution' "$out/checker.log"
        ;;
    kefir)
        IN="$input" measure check "$bin/kefir" --axiom-policy=allow-all-declared-axioms
        ;;
    con-ron)
        measure check "$bin/con-ron" --verified --jobs=4 "$input"
        ;;
    windowed|retention-only)
        measure plan "${7:-$project/retention}" "$scratch/plan" 1048576 4194304 < "$input"
        if [[ "$kernel" == retention-only ]]; then exit 0; fi
        WINDOW_PROFILE=1 measure check "${6:-$project/.lake/build/bin/window-check}" "$scratch/challenge.ndjson" "$input" "$scratch/plan"
        grep -Fxq "accepted 721845 solution declarations and ${WINDOW_BENCH_CLAIMS:-0} challenge declarations" "$out/checker.log"
        ;;
    *) exit 2 ;;
esac
