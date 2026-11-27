import ConLeche.Kernel.Expr
open ConLeche

@[noinline] private def dag (seed : Nat) : Nat → Expr
  | 0 => .bvar seed
  | depth + 1 => let child := dag seed depth; .app child child

def main (args : List String) : IO Unit := do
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
  IO.println "shared DAG equality and packed-word collision checks passed"
