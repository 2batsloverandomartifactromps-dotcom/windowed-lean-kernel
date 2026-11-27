#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "Usage: $0 MATHLIB_CHECKOUT MATHLIB.ndjson NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
project=$(realpath "$here/../..")
mathlib=$(realpath "$1")
solution=$(realpath "$2")
output=$(realpath -m "$3")
mkdir -- "$output"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
if [[ -d "$project/.lake/toolchain/bin" ]]; then
    export PATH="$project/.lake/toolchain/bin:$PATH"
fi
ulimit -s 262144
export LEAN_STACK_SIZE_KB=262144 LEAN_NUM_THREADS=16
upstream="$project/.lake/packages/con-leche/.lake/build/bin/con-leche"
checker="$project/.lake/build/bin/window-check"
planner="$project/retention"
challenge="$scratch/challenge.ndjson"

lean_path=$(cd "$mathlib" && lake env printenv LEAN_PATH)
cp -- "$here/Claim.lean" "$scratch/Claim.lean"
(
    cd "$scratch"
    export LEAN_PATH="$scratch:$lean_path"
    lean -o Claim.olean Claim.lean
    leanexport Claim -- Nat.exists_infinite_primes > "$challenge"
)
{
    date -u
    lean --version
    git -C "$mathlib" rev-parse HEAD
    git -C "$project/.lake/packages/con-leche" rev-parse HEAD
    wc -lc "$solution" "$challenge"
    sha256sum "$solution" "$challenge" "$upstream" "$checker" "$planner"
    lscpu | grep -E '^(CPU\(s\)|Model name|Thread\(s\) per core|Core\(s\) per socket):'
} > "$output/inputs.log"
printf 'trial\tvariant\tphase\telapsed_s\tuser_s\tsystem_s\tpeak_rss_KiB\tmajor_faults\tfs_inputs\tfs_outputs\texit\n' > "$output/runs.tsv"
printf 'trial\tvariant\tmemory_peak_bytes\tswap_peak_bytes\n' > "$output/memory.tsv"

run() {
    local trial=$1 variant=$2 rows=${3:-}
    printf '%s trial %s %s\n' "$(date -u +%T)" "$trial" "$variant"
    cat -- "$solution" "$challenge" > /dev/null
    systemd-run --user --quiet --wait --pipe -p MemoryMax=20G -p MemorySwapMax=0 \
        -p LimitSTACK=1073741824 /bin/bash "$here/trial.sh" \
        "$project" "$output" "$scratch" "$solution" "$challenge" "$trial" "$variant" "$rows"
}

# Alternate the order for the main pair. Interleave two exploratory window sizes.
run 1 upstream
run 1 1M 1048576
run 1 256K 262144
run 2 1M 1048576
run 2 upstream
run 1 4M 4194304
run 3 upstream
run 3 1M 1048576

python3 "$here/cold-cap.py" "$solution" "$challenge" "$output/cold-2GiB"
