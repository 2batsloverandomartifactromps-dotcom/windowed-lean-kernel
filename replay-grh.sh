#!/usr/bin/env bash
set -euo pipefail

project=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# != 1 ]]; then
    echo "Usage: $0 DOWNLOAD_DIRECTORY" >&2
    exit 2
fi
mkdir -p -- "$1"
cd -- "$1"
scratch=$(mktemp -d -- .replay.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT

base=https://math.mit.edu/~drew/grh
fetch() {
    local file=$1 digest=$2
    if [[ ! -f $file ]]; then
        curl --fail --location --retry 3 --silent --show-error \
            "$base/$file" --output "$scratch/$file"
        (cd "$scratch" && printf '%s  %s\n' "$digest" "$file" | sha256sum --check)
        mv -- "$scratch/$file" "$file"
    else
        printf '%s  %s\n' "$digest" "$file" | sha256sum --check
    fi
}

fetch solution.ndjson.zst 61a8938ad5f5e57397c1c0e3b954916af546d9004ade01c3555744a681b05381
fetch challenge.ndjson.zst c24ef99dab3556a52c7fb886e03cf22a242f3b96f82ae4cc40539e5d2f678ac6
zstd -dc --long=27 challenge.ndjson.zst > "$scratch/challenge.ndjson"
printf '%s  %s\n' bd484ac9886a96f26b1d9a7a59ebd45b7a70d102c015d4f31f9302bbdd6ab2b9 "$scratch/challenge.ndjson" | sha256sum --check

# Hash the uncompressed bytes as the planner reads them. Wait for both consumers.
exec 3> >(sha256sum > "$scratch/unpacked.sha256")
digest_pid=$!
zstd -dc --long=30 solution.ndjson.zst | tee /dev/fd/3 | "$project/retention" "$scratch/plan"
exec 3>&-
wait "$digest_pid"
read -r unpacked _ < "$scratch/unpacked.sha256"
[[ $unpacked == 5ea74b912147c5c93cc2b6d70cc727cf908df2f62ac6a20480a3fa02f6be244e ]] || {
    echo "Uncompressed solution digest mismatch" >&2
    exit 1
}

ulimit -s 262144
export LEAN_STACK_SIZE_KB=262144
export LEAN_NUM_THREADS=16
zstd -dc --long=30 solution.ndjson.zst | /usr/bin/time -f 'Checker elapsed %E, peak RSS %M KiB' \
    "$project/.lake/build/bin/window-check" "$scratch/challenge.ndjson" /dev/stdin "$scratch/plan"
