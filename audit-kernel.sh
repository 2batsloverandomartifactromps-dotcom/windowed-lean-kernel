#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")"
if [[ -d .lake/toolchain/bin ]]; then
    export PATH="$PWD/.lake/toolchain/bin:$PATH"
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 prepare-kernel.py
lake build +WindowCheck +WindowGraph +WindowMemoBounds
flat=(WindowKernel.extend WindowKernel.checkPreparedIO WindowKernel.checkPreparedExtensionIO
       WindowKernel.Extension.acceptsAppend WindowKernel.Certified.acceptsPrefix
       WindowKernel.accepted WindowKernel.challenge_model verifyBytes verifyResidentBytes
       ConLeche.Expr.instLevelParams_spec ConLeche.Expr.instantiateLevelArgs
       WindowKernel.scanCanonicalApp_eq WindowKernel.consume_app
       WindowByteCompare.modelCompare_sound WindowInputs.modelTee_capture
       CachedReceipt.reuse CachedReceipt.reuse_some_iff
       WindowKernel.SymbolCheckpoint.restore_capture WindowKernel.SymbolCheckpoint.restore_insert
       WindowKernel.scanLineFwd_extend WindowKernel.scanLineFwd_prepend WindowKernel.firstEnd_spec
       ConLeche.Expr.beqMemo_iff ConLeche.Expr.beqHasCompoundChild_eq_cached
       ConLeche.Expr.hasDeepChild_eq_cached ConLeche.Expr.hasCompoundChild_eq_cached
       ConLeche.FBase.find_eq_fused ConLeche.FBase.findTable_eq_fused
       ConLeche.FEnv.contains_eq ConLeche.Cached.recordJob_eq_noInstall
       ConLeche.Expr.instantiateRevRange_spec ConLeche.Expr.allLevelParamsDefinedC_spec
       ConLeche.Cached.constsResolveFC_spec ConLeche.Cached.matchesRevDomain_spec
       ConLeche.Cached.reuseRevDomainM_spec ConLeche.Cached.Runs.defeq_refl
       ConLeche.Cached.unfoldDefinitionI_eq_known ConLeche.Cached.cachedConstTypeM_spec
       ConLeche.Cached.strictConstTypeM_spec ConLeche.Cached.CSOK.constTy_arity_of_hit)
graph=(WindowGraph.checkModuleG_accept WindowGraph.checkAllG_covers WindowGraph.checkAllOfPath_models)
audit() {
local module=$1
shift
python3 - "$scratch/nanoda.json" "$@" <<'PY'
import json, sys
from pathlib import Path
Path(sys.argv[1]).write_text(json.dumps(dict(use_stdin=True, num_threads=4, nat_extension=True,
    string_extension=True, permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
    unpermitted_axiom_hard_error=True, pp_declars=sys.argv[2:], pp_to_stdout=True,
    print_success_message=True)))
PY

lake env leanexport "$module" -- "$@" |
    lake env nanoda_bin "$scratch/nanoda.json" > "$scratch/audit.log"
# The pretty printer alone can report a missing root with exit status zero.
python3 - "$scratch/audit.log" "$@" <<'PY'
import re, sys
from pathlib import Path
output = Path(sys.argv[1]).read_text()
for name in sys.argv[2:]:
    if not re.search(r"^(?:def|theorem|opaque) " + re.escape(name) + r"(?=[\s.{:])", output, re.M):
        sys.exit(f"missing independently checked declaration {name}")
last = output.rstrip().splitlines()[-1]
if not re.fullmatch(r"Checked [1-9][0-9]* declarations with no errors", last):
    sys.exit(output[-2000:])
print(last)
PY
}

audit WindowCheck "${flat[@]}"
audit WindowGraph "${graph[@]}"
audit WindowMemoBounds WindowKernel.directWalk_nodes_le WindowKernel.directEquality_nodes_le
