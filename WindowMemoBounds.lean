import ConLeche.Cached.ExprOpsC

namespace WindowKernel
open ConLeche

/-- Count expression occurrences, including repeated occurrences of a shared node
and the type of a local free variable. Names, levels and literal payloads are atomic. -/
def expressionNodes : Expr → Nat
  | .app f a | .lam f a | .forallE f a => 1 + expressionNodes f + expressionNodes a
  | .letE t v b => 1 + expressionNodes t + expressionNodes v + expressionNodes b
  | .proj _ _ a | .fvar _ a => 1 + expressionNodes a
  | _ => 1

private theorem leaf_nodes (e : Expr) (h : e.isCompoundF = false) : expressionNodes e = 1 := by
  cases e <;> simp_all [Expr.isCompoundF, expressionNodes]

private theorem shallow_nodes (e : Expr) (h : e.hasCompoundChild = false) : expressionNodes e ≤ 4 := by
  cases e <;> simp only [Expr.hasCompoundChild, Bool.or_eq_false_iff] at h <;>
    simp only [expressionNodes] <;> grind [leaf_nodes]

/-- The subtree where substitution and scope walks bypass shared-node memoization
contains at most thirteen expression occurrences, even if it is a DAG in memory. -/
theorem directWalk_nodes_le (e : Expr) (h : e.hasDeepChild = false) : expressionNodes e ≤ 13 := by
  cases e <;> simp only [Expr.hasDeepChild, Bool.or_eq_false_iff] at h <;>
    simp only [expressionNodes] <;> grind [shallow_nodes]

/-- A bottom-level equality comparison has at most four occurrences on the left. -/
theorem directEquality_nodes_le (e : Expr) (h : e.beqHasCompoundChild = false) : expressionNodes e ≤ 4 := by
  apply shallow_nodes
  have child : Expr.beqRecursive = Expr.isCompoundF := by funext a; cases a <;> rfl
  cases e <;> simp_all only [Expr.beqHasCompoundChild, Expr.hasCompoundChild, child]

end WindowKernel
