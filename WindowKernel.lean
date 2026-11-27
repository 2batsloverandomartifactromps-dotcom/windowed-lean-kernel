import ConLeche.Driver.CheckPool
import ConLeche.Verify.Cached.StreamIndex
import ConLeche.Model.PureChecker

/-! A batch can release its input once every job has passed. The history appearing
in `Certified.history` is existentially quantified in Prop and erased by Lean. -/
namespace WindowKernel
open ConLeche ConLeche.Cached

abbrev pins := natOpPinSets
abbrev limit := maxNatSizeDefault
abbrev Run := DeclsRun .verified pins limit none

private theorem appendRun {xs ys : List Declaration} {p q r : Nat × FEnv}
    (h : Run xs p q) (h' : Run ys q r) : Run (xs ++ ys) p r := by
  induction h with
  | nil => exact h'
  | cons step _ ih => exact .cons step (ih h')

/-- The index, environment, and verifier run for a particular declaration prefix.
This relation remains in `Prop` so its declaration history is erased. -/
def ChecksPrefix (count : Nat) (index : StreamIndex) (env : Env) (xs : Array Declaration) : Prop :=
  count = xs.size ∧ index = buildIndex xs ∧ env = streamEnv xs.toList ∧ NodupNames env ∧
    Run xs.toList (0, mkFEnv Env.empty) (count, mkFEnv env)

structure Certified where
  count : Nat
  index : StreamIndex
  env : Env
  history : ∃ xs, ChecksPrefix count index env xs

abbrev Certified.checks (s : Certified) : Array Declaration → Prop :=
  ChecksPrefix s.count s.index s.env

def empty : Certified :=
  ⟨0, {}, Env.empty, #[], rfl, rfl, rfl, by simp [NodupNames, Env.empty], .nil _⟩

theorem empty_checks : empty.checks #[] := by
  exact ⟨rfl, rfl, rfl, by simp [empty, NodupNames, Env.empty], .nil _⟩

/-- A checked batch extends the very prefix certified by its input. -/
structure Extension (s : Certified) (batch : Array Declaration) where
  certified : Certified
  checksAppend : ∀ {xs}, s.checks xs → certified.checks (xs ++ batch)

abbrev Passed (ix : FrozenIndex) (offset : Nat) (batch : Array Declaration) (i : Nat) :=
  ∀ hi : i < batch.size,
    recordJob .verified pins limit none ix (offset+i) batch[i] = .ok ()

private def checkRange (ix : FrozenIndex) (offset : Nat) (batch : Array Declaration)
    (lo hi : Nat) : Except String (PLift (∀ i, lo ≤ i → i < hi → Passed ix offset batch i)) :=
  go lo (fun _ _ h => by omega)
where
  go (i : Nat) (prev : ∀ j, lo ≤ j → j < i → Passed ix offset batch j) :
      Except String (PLift (∀ j, lo ≤ j → j < hi → Passed ix offset batch j)) :=
    if h : i < hi then
      if hb : i < batch.size then
        match he : recordJob .verified pins limit none ix (offset+i) batch[i] with
        | .error e => .error s!"declaration {offset+i} ({declCLabel batch[i]}): {e}"
        | .ok () => go (i+1) (fun j hj hji => by
            by_cases eq : j = i
            · subst j; exact fun _ => he
            · exact prev j hj (by omega))
      else .error "range outside the batch"
    else .ok ⟨fun j hj hjh => prev j hj (by omega)⟩
  termination_by hi-i

/-- The join is a separate call so the right half is evaluated while the left task
runs. Inlining it lets the compiler delay the right half until after `Task.get`. -/
@[noinline] private def joinRanges {P : Nat → Prop} {lo mid hi : Nat}
    (left : Task (Except String (PLift (∀ i, lo ≤ i → i < mid → P i))))
    (right : Except String (PLift (∀ i, mid ≤ i → i < hi → P i))) :
    Except String (PLift (∀ i, lo ≤ i → i < hi → P i)) := do
  let ⟨hl⟩ ← left.get
  let ⟨hr⟩ ← right
  return ⟨fun i hlo hhi => by
    by_cases h : i < mid
    · exact hl i hlo h
    · exact hr i (by omega) hhi⟩

private def parallelRanges (ix : FrozenIndex) (offset : Nat) (batch : Array Declaration)
    (lo hi : Nat) : (depth : Nat) →
    Except String (PLift (∀ i, lo ≤ i → i < hi → Passed ix offset batch i))
  | 0 => checkRange ix offset batch lo hi
  | depth+1 => do
    if hi-lo < 32 then return ← checkRange ix offset batch lo hi
    let mid := (lo+hi)/2
    let left := Task.spawn fun _ => parallelRanges ix offset batch lo mid depth
    let right := parallelRanges ix offset batch mid hi depth
    joinRanges left right

/-- Compute each installed constant and projection table once. Both the lookup
index and the ordered environment retain references to these same immutable values. -/
private def install (state : StreamIndex × Env) (pd : Declaration) : StreamIndex × Env :=
  let (ix, env) := state
  let cs := declConstantsC pd
  let ts := declTablesC pd
  let (idx, next) := insertConsts ix.base.idx ix.next cs
  let tbls := insertTables ix.base.tbls ix.firsts.size ts
  (⟨{ ix.base with idx, tbls }, ix.firsts.push ix.next, next⟩, env.pushDelta cs ts)

structure Prepared (s : Certified) (batch : Array Declaration) where
  offset : Nat
  index : StreamIndex
  env : Env
  offset_eq : offset = s.count
  index_eq : index = batch.foldl StreamIndex.add s.index
  env_eq : env = streamEnv batch.toList s.env

def prepare (s : Certified) (batch : Array Declaration) : Prepared s batch :=
  let pair := batch.foldl install (s.index, s.env)
  ⟨s.count, pair.1, pair.2, rfl,
    (Array.foldl_hom Prod.fst (g₁ := install) (g₂ := StreamIndex.add)
      (fun _ _ => rfl)).symm, by
      unfold streamEnv
      rw [Array.foldl_toList]
      exact (Array.foldl_hom Prod.snd (g₁ := install)
        (init := (s.index, s.env)) (xs := batch)
        (g₂ := fun e d => e.pushDelta (declConstants d) (declTables d))
        (fun _ d => by simp [install, declConstantsC_eq, declTablesC_eq])).symm⟩

private theorem commitChecks {s : Certified} (batch : Array Declaration) (p : Prepared s batch)
    (passes : ∀ i, 0 ≤ i → i < batch.size → Passed p.index.freeze p.offset batch i)
    {xs : Array Declaration} (history : s.checks xs) :
    ChecksPrefix (p.offset + batch.size) p.index p.env (xs ++ batch) := by
  obtain ⟨hc, hix, he, hnd, hrun⟩ := history
  have offset := p.offset_eq.trans hc
  have ii : p.index = buildIndex (xs ++ batch) := by simp [p.index_eq, hix, buildIndex]
  have ee : p.env = streamEnv (xs ++ batch).toList := by
    simp [p.env_eq, he, streamEnv, List.foldl_append]
  have jobs : ∀ k (hk : k < (xs ++ batch).size), xs.size ≤ k →
      recordJob .verified pins limit none (buildIndex (xs ++ batch)).freeze k (xs ++ batch)[k] = .ok () := by
    intro k hk hle
    have hk' : k-xs.size < batch.size := by simp at hk; omega
    have hp := passes (k-xs.size) (Nat.zero_le _) hk' hk'
    simpa [ii, offset, Nat.add_sub_of_le hle, Array.getElem_append_right hle] using hp
  have ht : (xs ++ batch).toList.take xs.size = xs.toList := by simp
  obtain ⟨fe, hbatch, chain, hfe⟩ := jobs_run_from (s := xs.size)
    (by rw [ht, ← he]; exact hnd) jobs (xs ++ batch).size (by simp) (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hbatch hfe
  have hdrop : (xs ++ batch).toList.drop xs.size = batch.toList := by simp
  rw [ht, hdrop, hfe, ← ee, ← he, ← hc, Array.size_append, ← hc] at hbatch
  have nd := chain.2.2.1 (ht ▸ he ▸ hnd)
  refine ⟨by simp [offset], ii, ee, ?_, ?_⟩
  · rw [hfe] at nd
    change NodupNames (streamEnv (xs ++ batch).toList) at nd
    rwa [ee]
  · simpa [p.offset_eq] using appendRun hrun hbatch

private def commit {s : Certified} (batch : Array Declaration) (p : Prepared s batch)
    (passes : ∀ i, 0 ≤ i → i < batch.size → Passed p.index.freeze p.offset batch i) :
    Extension s batch :=
  let certified : Certified := ⟨p.offset + batch.size, p.index, p.env, by
    obtain ⟨xs, hx⟩ := s.history
    exact ⟨xs ++ batch, commitChecks batch p passes hx⟩⟩
  ⟨certified, fun hx => commitChecks batch p passes hx⟩

def extend (s : Certified) (batch : Array Declaration) (depth : Nat) : Except String Certified := do
  let p := prepare s batch
  let ⟨passes⟩ ← parallelRanges p.index.freeze p.offset batch 0 batch.size depth
  return (commit batch p passes).certified

private structure CheckedRange (P : Nat → Prop) where
  lo : Nat
  hi : Nat
  checked : ∀ i, lo ≤ i → i < hi → P i

/-- An ordered, gap-free cover is required even if the work scheduler misbehaves. -/
private def collectRanges {P : Nat → Prop} (limit : Nat) (lo : Nat) :
    List (CheckedRange P) → Except String (PLift (∀ i, lo ≤ i → i < limit → P i))
  | [] => if h : limit ≤ lo then .ok ⟨by intros; omega⟩ else .error "missing check range"
  | r :: rs => do
    if h : r.lo = lo then
      let ⟨tail⟩ ← collectRanges limit r.hi rs
      return ⟨fun i hlo hlt => by
        by_cases hin : i < r.hi
        · exact r.checked i (h ▸ hlo) hin
        · exact tail i (by omega) hlt⟩
    else throw "out-of-order check range"

/-- Workers claim blocks dynamically. Only a pair of bounds per successful block
survives at runtime. The checked declarations retain their original index views. -/
def checkPreparedExtensionIO {s : Certified} (batch : Array Declaration) (p : Prepared s batch)
    (workers : Nat) : IO (Extension s batch) := do
  let ix := p.index.freeze
  let block := 16
  let tailBlock := 4
  -- Finer jobs near the end leave more opportunities to fill idle workers.
  let bulkJobs := (batch.size - workers * 64) / block
  let tailStart := bulkJobs * block
  let jobs := bulkJobs + (batch.size - tailStart + tailBlock - 1) / tailBlock
  let job (_ : Unit) (k : Nat) : IO (Unit × Except String (CheckedRange (Passed ix p.offset batch))) :=
    let (lo, len) := if k < bulkJobs then (k * block, block)
      else (tailStart + (k - bulkJobs) * tailBlock, tailBlock)
    let hi := min (lo + len) batch.size
    pure ((), (checkRange ix p.offset batch lo hi).map fun ⟨pass⟩ => ⟨lo, hi, pass⟩)
  let (_, result) ← parMapWorkersIO workers (fun _ => ()) job (List.range jobs)
  let ranges ← IO.ofExcept result
  let ⟨pass⟩ ← IO.ofExcept (collectRanges batch.size 0 ranges)
  return commit batch p pass

@[inline] def checkPreparedIO {s : Certified} (batch : Array Declaration) (p : Prepared s batch)
    (workers : Nat) : IO Certified := do
  return (← checkPreparedExtensionIO batch p workers).certified

/-- A certificate for known declarations witnesses their upstream acceptance. -/
theorem Certified.acceptsPrefix (s : Certified) {ds : Array Declaration} (h : s.checks ds) :
    checkDecls .verified pins limit ds = .ok s.env ∧ streamEnv ds.toList = s.env := by
  obtain ⟨_, _, he, _, hrun⟩ := h
  exact ⟨checkDecls_of_run .verified (justify := none) hrun, he.symm⟩

/-- Reusing a checked prefix and checking one more batch certifies their exact
concatenation for the upstream checker. -/
theorem Extension.acceptsAppend {s : Certified} {batch : Array Declaration}
    (extension : Extension s batch) {xs : Array Declaration} (h : s.checks xs) :
    checkDecls .verified pins limit (xs ++ batch) = .ok extension.certified.env :=
  (extension.certified.acceptsPrefix (extension.checksAppend h)).1

/-- A completed sequence of accepted batches witnesses an accepted upstream solution. -/
theorem accepted (s : Certified) : ∃ ds : Array Declaration,
    checkDecls .verified pins limit ds = .ok s.env ∧ streamEnv ds.toList = s.env := by
  obtain ⟨ds, hd⟩ := s.history
  exact ⟨ds, s.acceptsPrefix hd⟩

/-- The challenge needs only the ordered environment. Discard the solution's
lookup index before building the challenge-side index. -/
structure Finished where
  count : Nat
  env : Env
  valid : ∃ ds : Array Declaration, checkDecls .verified pins limit ds = .ok env ∧
    streamEnv ds.toList = env

def Certified.finish (s : Certified) : Finished := ⟨s.count, s.env, accepted s⟩

theorem Finished.challengeModel (s : Finished) (V : Type u) [SetTheory V]
    (challenge : Array Declaration)
    (pass : (checkDeclsWith .verified pins limit challenge (some s.env)).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf challenge.toList) := by
  obtain ⟨ds, hs, he⟩ := s.valid
  apply solution_model_exists V pins limit ds challenge
  · rw [hs]; rfl
  · simpa [checkChallenge, he] using pass

/-- Comparing the independent challenge against the retained environment gives the
same model guarantee as checking one monolithic solution. -/
theorem challenge_model (V : Type u) [SetTheory V] (s : Certified) (challenge : Array Declaration)
    (pass : (checkDeclsWith .verified pins limit challenge (some s.env)).isOk) :
    ∃ model, IsModel V model (· ∈ constantsOf challenge.toList) :=
  s.finish.challengeModel V challenge pass

end WindowKernel
