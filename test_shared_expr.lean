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

private def testUniverseSubstitution : IO Unit := do
  let u := Name.str .anonymous "u"
  let v := Name.str .anonymous "v"
  let constant := Name.str .anonymous "universeFixture"
  let replacement := Level.succ .zero
  let shortArgs := Expr.const constant [.param u]
  let twoArgs := Expr.const constant [.param v, replacement]
  let manyArgs := Expr.const constant [.zero, .param u, .max (.param v) replacement]
  let shallow := Expr.fvar 0 (.app shortArgs manyArgs)
  for (e, names, levels) in
      [(shortArgs, [u], [replacement]), (shortArgs, [v, u], [replacement]),
       (twoArgs, [u, v], [.zero, replacement]), (manyArgs, [u, v], [replacement]),
       (shallow, [u, v], [replacement, .zero]), (shallow, [u, v], [.param u, .param v])] do
    unless e.instLevelParams names levels == e.instantiateLevelParams names levels do
      throw (IO.userError "universe substitution changed on a shallow term")
  let shared := (List.range 800).foldl (fun e _ => Expr.app e e) shortArgs
  let expected := (List.range 800).foldl (fun e _ => Expr.app e e) (.const constant [replacement])
  unless shared.instLevelParams [u] [replacement] == expected do
    throw (IO.userError "universe substitution changed on a deep shared term")

private def testMemoHeight : IO Unit := do
  let u := Name.str .anonymous "heightFixture"
  let leaf := Expr.bvar 32768
  let ty := Expr.sort (.param u)
  let one := Expr.app leaf ty
  let two := Expr.letE ty ty one
  let three := Expr.lam one two
  let capped := Expr.proj u 0 (.app one three)
  let fv := Expr.fvar (2^64) two
  for (e, h) in [(leaf, 0), (ty, 0), (one, 1), (two, 2), (three, 3), (capped, 3), (fv, 3)] do
    unless e.memoHeight == h && e.hasCompoundChild == (h ≥ 2) &&
        e.beqHasCompoundChild == (h ≥ 2) && e.hasDeepChild == (h ≥ 3) do
      throw (IO.userError s!"incorrect memo height for bucket {h}")
  unless capped.hasLP && capped.bvarB == 32769 && fv.fvarB == 2^64 + 1 do
    throw (IO.userError "packed height interfered with a different field")
  let collision := Expr.bvar (32768 + 2^64)
  unless leaf.data == collision.data && !(leaf == collision) do
    throw (IO.userError "a packed-word collision did not reach exact comparison")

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
  testUniverseSubstitution
  testMemoHeight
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
  IO.println "shared DAG, memo-height, collision, domain, universe and constant arity checks passed"
