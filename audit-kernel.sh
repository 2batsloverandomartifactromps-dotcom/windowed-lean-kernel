#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")"
if [[ -d .lake/toolchain/bin ]]; then
    export PATH="$PWD/.lake/toolchain/bin:$PATH"
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

lake build WindowCheck
cat > "$scratch/nanoda.json" <<'EOF'
{
  "use_stdin": true,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "pp_declars": ["WindowKernel.extend", "WindowKernel.checkPreparedIO", "WindowKernel.Extension.acceptsAppend", "WindowKernel.Certified.acceptsPrefix", "WindowKernel.accepted", "WindowKernel.challenge_model", "verifyBytes"],
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF

# Asking nanoda to print the declarations also checks that the export
# actually contains them. A pretty-printer error alone returns exit status 0.
lake env leanexport WindowCheck -- WindowKernel.extend WindowKernel.checkPreparedIO \
    WindowKernel.Extension.acceptsAppend WindowKernel.Certified.acceptsPrefix \
    WindowKernel.accepted WindowKernel.challenge_model verifyBytes |
    lake env nanoda_bin "$scratch/nanoda.json" > "$scratch/audit.log"
if ! tail -n 1 "$scratch/audit.log" | grep -Ex 'Checked [1-9][0-9]* declarations with no errors'; then
    tail -n 8 "$scratch/audit.log" >&2
    exit 1
fi
