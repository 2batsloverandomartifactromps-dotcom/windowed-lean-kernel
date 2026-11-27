import ConLeche.Cached.CoreC
open ConLeche ConLeche.Cached

@[noinline] private def dag (seed : Nat) : Nat → Expr
  | 0 => .bvar seed
  | depth + 1 => let child := dag seed depth; .app child child

private def testRevDomain : IO Unit := do
  let ty := Expr.sort .zero
  let val := Expr.lit (.natVal 7)
  let domain := Expr.app (.bvar 1) (.bvar 0)
  let args := #[ty, val]
  let candidate := Expr.app ty val
  unless Cached.matchesRevDomain args 8 domain candidate do
    throw (IO.userError "reversed arguments failed to match their instantiated domain")
  if Cached.matchesRevDomain args 8 domain (.app val ty) ||
     Cached.matchesRevDomain args 0 domain candidate ||
     Cached.matchesRevDomain args 8 (.bvar 2) ty then
    throw (IO.userError "domain matcher accepted a wrong argument, depth, or index")
  let openArgs := #[Expr.bvar 0, val]
  if Cached.matchesRevDomain openArgs 8 (.bvar 1) (.bvar 0) then
    throw (IO.userError "domain matcher reused an open replacement before substituting it")
  let deep := (List.range 12).foldl (fun e _ => Expr.app e ty) (.bvar 0)
  let deepExpected := (List.range 12).foldl (fun e _ => Expr.app e ty) val
  for (body, values, guess, expected) in
      [(domain, args, candidate, candidate), (.bvar 1, openArgs, .bvar 0, val),
       (deep, #[val], deepExpected, deepExpected), (.bvar 3, args, ty, .bvar 1)] do
    let .ok (actual, _) := Cached.reuseRevDomainM body values guess {} |
      throw (IO.userError "domain instantiation failed")
    unless actual == expected do throw (IO.userError "incorrect instantiated domain")

private def checkConstArityCache : Except String Unit := do
  let name := Name.str .anonymous "arityFixture"
  let param := Name.str .anonymous "u"
  let ci := ConstantInfo.axiomInfo ⟨name, [param], .sort (.param param)⟩
  let fe := (mkFEnv Env.empty).push ci
  let malformed := Expr.const name []
  let wellFormed := Expr.const name [.zero]
  let .ok (_, afterUnchecked) := constTyAtM fe name name [] {}
    | throw "non-strict conversion failed"
  if afterUnchecked.constTyAt[malformed]?.isSome then
    throw "the non-strict read cached a malformed key"
  let .error (.invalid reason) := inferI .verified fe false 4 false 0 malformed afterUnchecked
    | throw "full inference accepted an incorrect universe arity"
  unless reason.startsWith "incorrect number of universe levels" do
    throw s!"unexpected reason {reason}"
  let .ok (first, afterFull) := inferI .verified fe false 4 false 0 wellFormed afterUnchecked
    | throw "full inference rejected a valid arity"
  unless first == .sort .zero && afterFull.constTyAt.size == 1 && afterFull.inferC.isEmpty do
    throw "full inference did not use the checked type cache"
  let .ok (second, afterIO) := inferI .verified fe false 4 true 0 wellFormed afterFull
    | throw "IO inference rejected a valid arity"
  unless first == second && afterIO.constTyAt.size == 1 && afterIO.inferIOC.isEmpty do
    throw "IO inference did not share the checked type cache"

def main (args : List String) : IO Unit := do
  testRevDomain
  IO.ofExcept checkConstArityCache
  -- Equal values read separately prevent common-subexpression elimination of the two DAGs.
  let [left, right] := args | throw (IO.userError "expected two equal seeds")
  let some a := left.toNat? | throw (IO.userError "invalid left seed")
  let some b := right.toNat? | throw (IO.userError "invalid right seed")
  let l := dag a 800
  let r := dag b 800
  unless l == r do throw (IO.userError "separately allocated shared DAGs differ")
  -- Both indices saturate the loose-variable bound. Hashing Nat discards the high word.
  let different := dag (b + 2^64) 800
  unless l.data == different.data do throw (IO.userError "test requires a packed-word collision")
  if l == different then throw (IO.userError "unequal colliding DAGs compared equal")
  -- The same shared body is visited at two binder depths by the substitution walk.
  let shared := dag 1 800
  let value := Expr.lit (.natVal 7)
  let pair := Expr.app shared (.lam (.sort .zero) shared)
  let closed := (List.range 800).foldl (fun e _ => Expr.app e e) value
  let expected := Expr.app (dag 0 800) (.lam (.sort .zero) closed)
  unless pair.instantiateRev #[value] == expected do throw (IO.userError "substitution lost binder depth")
  IO.println "shared DAG, collision, domain instantiation and constant arity checks passed"
