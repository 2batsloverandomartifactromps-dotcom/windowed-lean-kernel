#!/usr/bin/env bash
# Run in a fresh cgroup for each observation. run.sh supplies the paths.
set -euo pipefail
project=$1 output=$2 scratch=$3 solution=$4 challenge=$5 trial=$6 variant=$7 rows=$8
log="$output/$trial-$variant.log"
plan="$scratch/plan-$trial-$variant"
ulimit -s 262144
export LEAN_STACK_SIZE_KB=262144 LEAN_NUM_THREADS=16

measure() {
    local phase=$1
    shift
    local status=0
    /usr/bin/time -q -o "$scratch/time" -f '%e\t%U\t%S\t%M\t%F\t%I\t%O\t%x' \
        "$@" >> "$log" 2>&1 || status=$?
    printf '%s\t%s\t%s\t' "$trial" "$variant" "$phase" >> "$output/runs.tsv"
    cat "$scratch/time" >> "$output/runs.tsv"
    return "$status"
}

if [[ "$variant" == upstream ]]; then
    measure check "$project/.lake/packages/con-leche/.lake/build/bin/con-leche" \
        --verified --jobs=16 --compare "$challenge" "$solution"
    grep -Fq 'axiom Nat.exists_infinite_primes justified by the solution' "$log"
else
    measure plan "$project/retention" "$plan" "$rows" 4194304 < "$solution"
    measure check "$project/.lake/build/bin/window-check" "$challenge" "$solution" "$plan"
    grep -Fxq 'justified axiom Nat.exists_infinite_primes' "$log"
    du -sb "$plan" >> "$log"
    rm -r -- "$plan"
fi
cgroup=$(sed -n 's/^0:://p' /proc/self/cgroup)
read -r peak < "/sys/fs/cgroup$cgroup/memory.peak"
read -r swap < "/sys/fs/cgroup$cgroup/memory.swap.peak"
printf '%s\t%s\t%s\t%s\n' "$trial" "$variant" "$peak" "$swap" >> "$output/memory.tsv"
