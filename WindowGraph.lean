import ConLeche.Verify.Driver.Worker
import ConLeche.Model.Modular.SeesMain

/-! Each module's read and interface checks run on the current snapshot. An
in-memory memo can reuse the own-record checks at exactly the same filled input. -/
namespace WindowGraph

open ConLeche ConLeche.Cached ConLeche.Driver ConLeche.Frontend.Olean

structure KernelInput where
  ctx : Array Declaration
  own : Array Declaration
  deriving DecidableEq

private def KernelInput.records (input : KernelInput) : Array Declaration :=
  input.ctx ++ input.own

private abbrev CheckResult := Except (CheckError × Nat)

private abbrev Pass (ds : Array Declaration) (ix : FrozenIndex) (k : Nat) :=
  ∀ hk : k < ds.size,
    recordJob .verified natOpPinSets maxNatSizeDefault none ix k ds[k] = .ok ()

abbrev OwnJobs (input : KernelInput) : Prop :=
  ∀ k, input.ctx.size ≤ k → k < input.records.size →
    Pass input.records (buildIndex input.records).freeze k

structure KernelMemo where
  input : KernelInput
  ownJobs : OwnJobs input

structure CheckedModule where
  memo : Option KernelMemo
  reused : Bool

/-! The memo budget charges for materialized declarations and expressions, including
theorem bodies and scalar payloads. Counting every occurrence of a shared node
makes admission conservative, and the walk stops when the budget is exhausted. -/

private inductive Cell
  | decl (d : Declaration)
  | consts (cs : List ConstantInfo)
  | value (cv : ConstantVal)
  | rules (rs : List RecRule)
  | expr (e : Expr)
  | exprs (es : List Expr)
  | level (l : Level)
  | levels (ls : List Level)
  | name (n : Name)
  | names (ns : List Name)
  | nat (value : Nat)
  | string (value : String)

private def hintCells : ReducibilityHint → List Cell
  | .regular n => [.nat n]
  | _ => []

private def fireCells : RecRuleFire → List Cell
  | .plain => []
  | .levels levels => [.levels levels]
  | .nested levels pins => [.levels levels, .exprs pins]

private def constCells : ConstantInfo → List Cell
  | .axiomInfo cv | .thmInfo cv => [.value cv]
  | .defnInfo cv value hint => [.value cv, .expr value] ++ hintCells hint
  | .indInfo cv caps => [.value cv, .names caps.all, .names caps.ctors, .nat caps.nparams, .nat caps.nIdx]
  | .ctorInfo cv params fields family => [.value cv, .nat params, .nat fields, .name family]
  | .recInfo cv major prefixCount _ rules => [.value cv, .nat major, .nat prefixCount, .rules rules]

private def children : Cell → List Cell
  | .decl (.axiomDecl cv) | .decl (.quotDecl _ cv) => [.value cv]
  | .decl (.defnDecl cv value hint) => [.value cv, .expr value] ++ hintCells hint
  | .decl (.thmDecl cv value) | .decl (.opaqueDecl cv value) => [.value cv, .expr value]
  | .decl (.indDecl cs n) => [.consts cs, .nat n]
  | .consts (c :: cs) => .consts cs :: constCells c
  | .value cv => [.name cv.name, .names cv.levelParams, .expr cv.type]
  | .rules (rule :: rules) =>
    [.name rule.ctor, .nat rule.nfields, .expr rule.rhs, .rules rules] ++ fireCells rule.fire
  | .expr (.bvar i) => [.nat i]
  | .expr (.fvar i type) => [.nat i, .expr type]
  | .expr (.sort u) => [.level u]
  | .expr (.const n levels) => [.name n, .levels levels]
  | .expr (.app f a) | .expr (.lam f a) | .expr (.forallE f a) => [.expr f, .expr a]
  | .expr (.letE type value body) => [.expr type, .expr value, .expr body]
  | .expr (.lit (.natVal n)) => [.nat n]
  | .expr (.lit (.strVal s)) => [.string s]
  | .expr (.proj n i arg) => [.name n, .nat i, .expr arg]
  | .exprs (e :: es) => [.expr e, .exprs es]
  | .level (.succ u) => [.level u]
  | .level (.max u v) | .level (.imax u v) => [.level u, .level v]
  | .level (.param n) => [.name n]
  | .levels (l :: ls) => [.level l, .levels ls]
  | .name (.str p s) => [.name p, .string s]
  | .name (.num p n) => [.name p, .nat n]
  | .names (n :: ns) => [.name n, .names ns]
  | _ => []

private def payloadWords : Cell → Nat
  | .string text => (text.utf8ByteSize + 7) / 8
  | .nat value => value.log2 / 64
  | _ => 0

private def spend (remaining : Nat) : List Cell → Option Nat
  | [] => some remaining
  | cell :: rest =>
    let words := 8 + payloadWords cell
    if _h : words ≤ remaining then
      spend (remaining - words) (children cell ++ rest)
    else none
termination_by remaining
decreasing_by dsimp [words] at _h ⊢; omega

/-- Estimated machine words retained by graph memos. Defaults keep the
resident budget small. An explicit total can also admit one larger module. -/
structure CacheBudget where
  totalWords : Nat := 2000000
  entryWords : Nat := 250000

def CacheBudget.ofTotal (words : Nat) : CacheBudget := ⟨words, words⟩

private def CacheBudget.entryLimit (budget : CacheBudget) : Nat :=
  min budget.entryWords budget.totalWords

private def spendArray (remaining : Nat) (ds : Array Declaration) : Option Nat :=
  ds.foldlM (fun fuel d => spend fuel [.decl d]) remaining

/-- An estimated machine-word charge, limited to a bounded traversal. -/
def KernelMemo.admissionWeight (memo : KernelMemo) (limit : Nat) : Option Nat := do
  if limit < 16 then none else do
    let remaining ← spendArray (limit - 16) memo.input.ctx
    let remaining ← spendArray remaining memo.input.own
    return limit - remaining

private structure CacheEntry where
  name : Name
  memo : KernelMemo
  weight : Nat

/-- Bounded resident memo table. Entries are newest first. -/
structure Cache where
  entries : List CacheEntry := []

def Cache.lookup (cache : Cache) (name : Name) : Option KernelMemo :=
  (cache.entries.find? (·.name == name)).map (·.memo)

def Cache.remember (cache : Cache) (name : Name) (memo : KernelMemo)
    (budget : CacheBudget := {}) : Cache := Id.run do
  let previous := cache.entries.filter (·.name != name)
  let weight := memo.admissionWeight budget.entryLimit
  let mut kept := weight.toArray.map fun words => ⟨name, memo, words⟩
  let mut total := weight.getD 0
  for entry in previous do
    if entry.weight > budget.entryLimit then continue
    if kept.size == 64 || total + entry.weight > budget.totalWords then break
    kept := kept.push entry
    total := total + entry.weight
  return ⟨kept.toList⟩

private def checkJobs (ds : Array Declaration) (ix : FrozenIndex) (start i : Nat)
    (passed : ∀ k, start ≤ k → k < i → Pass ds ix k) :
    CheckResult (PLift (∀ k, start ≤ k → k < ds.size → Pass ds ix k)) := do
  if hi : i < ds.size then
    match he : recordJob .verified natOpPinSets maxNatSizeDefault none ix i ds[i] with
    | .error err => throw (err, i)
    | .ok () =>
      checkJobs ds ix start (i+1) fun k hk hki => by
        by_cases eq : k = i
        · subst k
          exact fun _ => he
        · exact passed k hk (by omega)
  else
    pure ⟨fun k hk hk' => passed k hk (by omega)⟩
termination_by ds.size-i

/-- Equality compares all declarations, including theorem values, at their own
ordered positions. Both the lookup context and the checked records are keys. -/
def checkKernel (input : KernelInput) (previous : Option KernelMemo) :
    CheckResult ({memo : KernelMemo // memo.input = input} × Bool) := do
  if let some memo := previous then
    if h : memo.input = input then return (⟨memo, h⟩, true)
  let records := input.records
  let ⟨passed⟩ ← checkJobs records (buildIndex records).freeze input.ctx.size input.ctx.size
    (fun _ hs hi => False.elim (Nat.not_lt_of_ge hs hi))
  return (⟨⟨input, passed⟩, rfl⟩, false)

/-- To keep proof-body materialization within the entry budget, stop after
the first record that cannot be admitted. Large modules use the existing
streaming worker, which loads each theorem in its own job. -/
private def fillBounded {μ : Type → Type} [CheckerIO μ] (sp : Roots) (refs : Array ModRef) :
    ValueCache → List Declaration → Array Declaration → Nat →
    μ (Except CheckError (Option (Array Declaration)))
  | _, [], acc, _ => pure (.ok (some acc))
  | cache, d :: ds, acc, remaining => do
    match ← fillRecord sp refs cache d with
    | (_, .error error) => return .error error
    | (cache, .ok d) =>
      match spend remaining [.decl d] with
      | none => return .ok none
      | some remaining => fillBounded sp refs cache ds (acc.push d) remaining

private def prepareBounded {μ : Type → Type} [CheckerIO μ] (sp : Roots) (m : Name)
    (w : WorkerRead) (budget : CacheBudget) : μ (Except CheckError (Option (Array Declaration))) :=
  match spendArray (budget.entryLimit - 16) w.reach.ctx with
  | none => pure (.ok none)
  | some remaining =>
    fillBounded sp #[⟨m, w.home.frontier⟩] w.values w.own.toList #[] remaining

private def checkStreaming {μ : Type → Type} [CheckerIO μ] (sp : Roots) (m : Name)
    (w : WorkerRead) (jobs : Nat) : μ (CheckResult CheckedModule) := do
  let records := w.reach.ctx ++ w.own
  let jr := Jobs.plain records
  let res ← checkOleansG .verified maxNatSizeDefault .off 0 0 0 jobs sp
    #[⟨m, w.home.frontier⟩] jr w.reach.ctx.size false w.values
  return res.map fun _ => ⟨none, false⟩

/-- Modular checking with optional reuse of the own-record jobs. The complete
worker read, including the current import/capture checks, precedes each lookup. -/
def checkModuleG {μ : Type → Type} [CheckerIO μ] (rd : OleanReads μ) (sp : Roots)
    (m : Name) (previous : Option KernelMemo := none) (jobs : Nat := 1) (budget : CacheBudget := {}) :
    μ (CheckResult CheckedModule) := do
  match ← workerRead rd m .off 0 jobs with
  | .error error => return .error error
  | .ok w =>
    match ← prepareBounded sp m w budget with
    | .error error => return .error (error, 0)
    | .ok none => checkStreaming sp m w jobs
    | .ok (some own) =>
      return (checkKernel ⟨w.reach.ctx, own⟩ previous).map fun (memo, reused) =>
        ⟨some memo.val, reused⟩

/-- Kahn's order is a scheduling hint. Only a permutation of the positions can
select the worklist. Any other result uses the graph's original worklist. -/
def orderedNodes (nodes : Array Graph.Node) (order : List Nat) : List Graph.Node :=
  if order.mergeSort = List.range nodes.size then
    order.filterMap fun k => nodes[k]?
  else nodes.toList

theorem orderedNodes_contains (nodes : Array Graph.Node) (order : List Nat)
    {node : Graph.Node} (hnode : node ∈ nodes.toList) : node ∈ orderedNodes nodes order := by
  unfold orderedNodes
  split
  next sorted =>
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hnode)
    have hsorted : i ∈ order.mergeSort := by rw [sorted]; exact List.mem_range.mpr hi
    have horder : i ∈ order := (List.mergeSort_perm order _).mem_iff.mp hsorted
    exact List.mem_filterMap.mpr ⟨i, horder, Array.getElem?_eq_getElem hi⟩
  next => exact hnode

structure GraphResult where
  cache : Cache := {}
  checked : Array Name := #[]
  reused : Array Name := #[]

private def GraphResult.add (acc : GraphResult) (m : Name) (r : CheckedModule)
    (budget : CacheBudget) : GraphResult :=
  let acc := match r.memo with
    | none => acc
    | some memo => { acc with cache := acc.cache.remember m memo budget }
  if r.reused then { acc with reused := acc.reused.push m }
  else { acc with checked := acc.checked.push m }

private def checkNodesG {μ : Type → Type} [CheckerIO μ] (rd : OleanReads μ) (sp : Roots)
    (previous : Name → Option KernelMemo) (jobs : Nat) (budget : CacheBudget) :
    List Graph.Node → GraphResult → μ (Except (Name × (CheckError × Nat)) GraphResult)
  | [], acc => pure (.ok acc)
  | node :: rest, acc => do
    let m := node.1
    match ← checkModuleG rd sp m (previous m) jobs budget with
    | .error error => return .error (m, error)
    | .ok r => checkNodesG rd sp previous jobs budget rest (acc.add m r budget)

/-- Check every node of a freshly read graph with a bounded result cache. -/
def checkAllG {μ : Type → Type} [CheckerIO μ] (rd : OleanReads μ) (sp : Roots)
    (nodes : Array Graph.Node) (previous : Name → Option KernelMemo) (jobs : Nat := 1)
    (budget : CacheBudget := {}) :
    μ (Except (Name × (CheckError × Nat)) GraphResult) :=
  let order := Graph.kahn (Graph.depsOf (Graph.indexOf nodes) nodes)
  checkNodesG rd sp previous jobs budget (orderedNodes nodes order.toList) {}

private theorem checkNodesG_covers {rd : OleanReads ModelIO} {sp : Roots} {fs : FS}
    {previous : Name → Option KernelMemo} {jobs : Nat} {budget : CacheBudget} {todo : List Graph.Node}
    {acc result : GraphResult} {hs hs' : HS}
    (h : (checkNodesG rd sp previous jobs budget todo acc : ModelIO _) fs hs (.ok (.ok result)) hs') :
    ∀ node ∈ todo, ∃ r,
      ModelIO.CanGive (checkModuleG rd sp node.1 (previous node.1) jobs budget) fs (.ok r) := by
  induction todo generalizing acc hs with
  | nil => simp
  | cons node rest ih =>
    simp only [checkNodesG, ModelIO.bind_ok] at h
    obtain ⟨worker, mid, hw, h⟩ := h
    cases worker with
    | error error => simp [ModelIO.pure_iff] at h
    | ok r =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨r, hs, mid, hw⟩
      · exact ih h e he

/-- A successful traversal includes a successful current-snapshot check for
every node of the actual graph, independently of the scheduling order. -/
theorem checkAllG_covers {rd : OleanReads ModelIO} {sp : Roots} {fs : FS}
    {nodes : Array Graph.Node} {previous : Name → Option KernelMemo} {jobs : Nat}
    {result : GraphResult} {budget : CacheBudget}
    (h : ModelIO.CanGive (checkAllG rd sp nodes previous jobs budget) fs (.ok result)) :
    ∀ n ∈ nodes.toList, ∃ r,
      ModelIO.CanGive (checkModuleG rd sp n.1 (previous n.1) jobs budget) fs (.ok r) := by
  obtain ⟨_, _, h⟩ := h
  intro node member
  exact checkNodesG_covers h node (orderedNodes_contains _ _ member)

private def HomeGood (sp : Roots) (fs : FS) (values : Array ModRef) : Prop :=
  ∀ md ∈ values, ∃ f r a, ModelIO.CanGive (readFiles sp md.name .private) fs (.ok f) ∧
    f.viewRegion .private = some (r, a) ∧ md.frontier.Good r

private theorem fillRecord_ok {sp : Roots} {fs : FS} {values : Array ModRef}
    {cache next : ValueCache} {d filled : Declaration} {hs hs' : HS}
    (good : HomeGood sp fs values) (hc : CacheOK sp fs values cache)
    (h : (fillRecord sp values cache d : ModelIO _) fs hs (.ok (next, .ok filled)) hs') :
    CacheOK sp fs values next ∧ filled = fillDecl (fillOf sp fs values) d := by
  have plain {d : Declaration} (hd : fillDecl (fillOf sp fs values) d = d)
      (h : (pure (cache, Except.ok d) : ModelIO (ValueCache × Except CheckError Declaration))
          fs hs (.ok (next, .ok filled)) hs') :
      CacheOK sp fs values next ∧ filled = fillDecl (fillOf sp fs values) d := by
    simp only [ModelIO.pure_iff, Except.ok.injEq] at h
    obtain ⟨heq, -⟩ := h
    cases heq
    exact ⟨hc, hd.symm⟩
  cases d with
  | thmDecl cv value =>
    cases value
    case bvar code =>
      simp only [fillRecord, ModelIO.bind_ok] at h
      obtain ⟨out, _, hread, h⟩ := h
      obtain ⟨hcache, hval⟩ := readValue_spec good hc hread
      obtain ⟨cache', err⟩ := out
      cases err with
      | error error => simp [ModelIO.pure_iff] at h
      | ok expr =>
        simp only [ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨heq, -⟩ := h
        cases heq
        exact ⟨hcache, by simp [fillDecl, fillOf_value (hval expr rfl)]⟩
    all_goals exact plain rfl h
  | _ => exact plain rfl h

private theorem fillBounded_ok {sp : Roots} {fs : FS} {values : Array ModRef} {remaining : Nat}
    {cache : ValueCache} {ds : List Declaration} {acc filled : Array Declaration} {hs hs' : HS}
    (good : HomeGood sp fs values) (hc : CacheOK sp fs values cache)
    (h : (fillBounded sp values cache ds acc remaining : ModelIO _) fs hs (.ok (.ok (some filled))) hs') :
    filled.toList = acc.toList ++ ds.map (fillDecl (fillOf sp fs values)) := by
  induction ds generalizing cache acc remaining hs with
  | nil =>
    simp only [fillBounded, ModelIO.pure_iff, Except.ok.injEq, Option.some.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | cons d ds ih =>
    simp only [fillBounded, ModelIO.bind_ok] at h
    obtain ⟨⟨next, result⟩, mid, hrecord, h⟩ := h
    cases result with
    | error error => simp [ModelIO.pure_iff] at h
    | ok record =>
      obtain ⟨hcache, hf⟩ := fillRecord_ok good hc hrecord
      cases hspend : spend remaining [.decl record] with
      | none => simp [hspend, ModelIO.pure_iff] at h
      | some budget =>
        simp only [hspend] at h
        rw [ih hcache h, Array.toList_push, hf]
        simp

private theorem KernelMemo.run (memo : KernelMemo)
    (hnodup : NodupNames (streamEnv memo.input.ctx.toList)) :
    DeclsRun .verified natOpPinSets maxNatSizeDefault none memo.input.own.toList
      (memo.input.ctx.size, mkFEnv (streamEnv memo.input.ctx.toList))
      (memo.input.ctx.size + memo.input.own.size,
        mkFEnv (streamEnv memo.input.own.toList (streamEnv memo.input.ctx.toList))) := by
  apply checkDecls_of_jobs_from hnodup
  intro k hk hstart
  exact memo.ownJobs k hstart hk hk

private theorem prepareBounded_ok {R : Roots} {fs : FS} {m : Name} {w : WorkerRead}
    {budget : CacheBudget}
    {hs hs' : HS} {own : Array Declaration} (good : HomeGood R fs #[⟨m, w.home.frontier⟩])
    (cache : CacheOK R fs #[⟨m, w.home.frontier⟩] w.values)
    (h : (prepareBounded R m w budget : ModelIO _) fs hs (.ok (.ok (some own))) hs') :
    own.toList = w.own.toList.map (fillDecl (fillOf R fs #[⟨m, w.home.frontier⟩])) := by
  cases hbudget : spendArray (budget.entryLimit - 16) w.reach.ctx with
  | none => simp [prepareBounded, hbudget, ModelIO.pure_iff] at h
  | some remaining =>
    simp only [prepareBounded, hbudget] at h
    simpa using fillBounded_ok good cache h

private theorem resultInput {input : KernelInput} {previous : Option KernelMemo}
    {result : CheckedModule}
    (h : (checkKernel input previous).map
      (fun (memo, reused) => (⟨some memo.val, reused⟩ : CheckedModule)) = .ok result) :
    ∃ memo, result.memo = some memo ∧ memo.input = input := by
  cases hc : checkKernel input previous with
  | error err => simp [hc, Except.map] at h
  | ok ans =>
    obtain ⟨memo, reused⟩ := ans
    simp only [hc, Except.map, Except.ok.injEq] at h
    subst result
    exact ⟨memo, rfl, memo.property⟩

private theorem checkStreaming_accept {sp R : Roots} {fs : FS} {m : Name} {jobs : Nat}
    {w : WorkerRead} {result : CheckedModule} {hs hs' : HS}
    (hR : R.Ok fs) (hp : R.bare = sp) (facts : WorkerFacts natOpPinSets sp fs m jobs w)
    (h : (checkStreaming R m w jobs : ModelIO _) fs hs (.ok (.ok result)) hs') :
    WorkerAccepted natOpPinSets sp fs m jobs := by
  simp only [checkStreaming, ModelIO.bind_ok] at h
  obtain ⟨value, mid, hv, h⟩ := h
  cases value with
  | error e => simp [Except.map, ModelIO.pure_iff] at h
  | ok resultValue =>
    cases resultValue
    have verdict : (verdictG "--verified" w.own.size 0 (w.reach.ctx ++ w.own) (.ok ()) :
        ModelIO _) fs mid (.ok 0) mid := by
      simp [verdictG, outLine, ModelIO.bind_ok, ModelIO.liftIO_iff, ModelIO.pure_iff]
    have run := worker_tail hR hp facts "--verified" "" false 0 0 0
      (Jobs.plain (w.reach.ctx ++ w.own)) (.ok ()) hs mid hv 0 mid verdict rfl
    exact run.accepted

/-- An accepted graph worker on the current model snapshot has the upstream
worker's full acceptance. A memo contributes only proofs for the exact current
context and filled declarations, regardless of the snapshot on which it was built. -/
theorem checkModuleG_accept {rd : OleanReads ModelIO} {sp R : Roots} {fs : FS} {m : Name}
    {previous : Option KernelMemo} {jobs : Nat} {budget : CacheBudget}
    {result : CheckedModule} {hs hs' : HS}
    (hrd : OleanReads.Within fs fs rd sp) (hR : R.Ok fs) (hp : R.bare = sp)
    (h : (checkModuleG rd R m previous jobs budget : ModelIO _) fs hs (.ok (.ok result)) hs') :
    WorkerAccepted natOpPinSets sp fs m jobs := by
  simp only [checkModuleG, ModelIO.bind_ok] at h
  obtain ⟨worker, mid, hw, h⟩ := h
  cases worker with
  | error err => simp [ModelIO.pure_iff] at h
  | ok w =>
    have facts := workerRead_ok hrd hw
    simp only [ModelIO.bind_ok] at h
    obtain ⟨filled, _, hfilled, h⟩ := h
    cases filled with
    | error err => simp [ModelIO.pure_iff] at h
    | ok input =>
      cases input with
      | none => exact checkStreaming_accept hR hp facts h
      | some own =>
        have good : HomeGood R fs #[⟨m, w.home.frontier⟩] := by
          intro md hmd
          obtain ⟨f, r, a, hf, hv, hg⟩ := workerFacts_good facts md hmd
          exact ⟨f, r, a, readFiles_rev hR (hp ▸ hf), hv, hg⟩
        have hone := prepareBounded_ok good (CacheOK.roots hR (by rw [hp]; exact facts.values)) hfilled
        rw [fillOf_roots hR, hp] at hone
        simp only [ModelIO.pure_iff, Except.ok.injEq] at h
        obtain ⟨memo, _, heq⟩ := resultInput h.1.symm
        have hnd : NodupNames (streamEnv memo.input.ctx.toList) := by
          rw [heq]
          exact nodupNames_streamEnv facts.nodup
        have hrun := memo.run hnd
        rw [heq] at hrun
        apply WorkerRan.accepted (maxNatSize := maxNatSizeDefault)
        refine ⟨w, facts, ?_⟩
        have hsize : own.size = w.own.size := by
          simpa only [Array.length_toList, List.length_map] using congrArg List.length hone
        simpa [hone, hsize] using hrun

/-- Compose modular workers run against the current snapshot. Each worker's
previous memo can originate on any snapshot, since the worker validates its
exact current proof-bearing inputs before reuse. -/
theorem graph_models (V : Type u) [SetTheory V] {sp resolved : Roots}
    {fs : FS} {r : Name} {graphJobs jobs : Nat} {nodes : Array Graph.Node}
    {rd : OleanReads ModelIO} {budget : CacheBudget} (hsp : sp.bare = sp)
    (hreads : OleanReads.Within fs fs rd sp)
    (hgraph : ModelIO.CanGive (Graph.graphOf sp [r] graphJobs) fs (.ok (nodes, resolved)))
    (hworkers : ∀ m ∈ nodes.toList.map (·.1), ∃ previous result,
      ModelIO.CanGive (checkModuleG rd resolved m previous jobs budget) fs (.ok result)) :
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure sp fs #[r] m → IsModel V (model m) (moduleConstants sp fs m)) ∧
      (∀ m n m', InClosure sp fs #[r] m → Sees sp fs m n m' → model m n = model m' n) := by
  obtain ⟨_, _, hgraph⟩ := hgraph
  obtain ⟨rank, headers, roots, edges, distinct, hresolved, hbare⟩ := Graph.graphOf_ok hsp hgraph
  apply Compose.closure_sees_isModel V (pins := natOpPinSets) nodes.toList rank
    (fun e he => (headers e he).plain) edges distinct _ (roots r (by simp))
  intro m hm
  obtain ⟨_, _, _, _, hworker⟩ := hworkers m hm
  exact ⟨jobs, checkModuleG_accept hreads hresolved hbare hworker⟩

/-- The successful worker traversal of a freshly checked graph gives a
compatible family of models on the current snapshot. Cache contents and
the scheduler's order do not constrain the claim. -/
theorem checkAllG_models (V : Type u) [SetTheory V] {sp resolved : Roots}
    {fs : FS} {r : Name} {graphJobs jobs : Nat} {nodes : Array Graph.Node}
    {rd : OleanReads ModelIO} {previous : Name → Option KernelMemo} {result : GraphResult}
    {budget : CacheBudget}
    (hsp : sp.bare = sp) (hreads : OleanReads.Within fs fs rd sp)
    (hgraph : ModelIO.CanGive (Graph.graphOf sp [r] graphJobs) fs (.ok (nodes, resolved)))
    (hwork : ModelIO.CanGive (checkAllG rd resolved nodes previous jobs budget) fs (.ok result)) :
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure sp fs #[r] m → IsModel V (model m) (moduleConstants sp fs m)) ∧
      (∀ m n m', InClosure sp fs #[r] m → Sees sp fs m n m' → model m n = model m' n) := by
  apply graph_models V hsp hreads hgraph
  intro m hm
  obtain ⟨node, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨r, hr⟩ := checkAllG_covers hwork node he
  exact ⟨previous node.1, r, hr⟩

/-- The graph worker's concrete read configuration: resolve the current
snapshot's roots, then check every module with those reads. -/
theorem checkAllOfPath_models (V : Type u) [SetTheory V] {sp resolved : Roots}
    {fs : FS} {r : Name} {graphJobs jobs : Nat} {nodes : Array Graph.Node}
    {previous : Name → Option KernelMemo} {result : GraphResult} {budget : CacheBudget}
    (hsp : sp.bare = sp)
    (hgraph : ModelIO.CanGive (Graph.graphOf sp [r] graphJobs) fs (.ok (nodes, resolved)))
    (hwork : ModelIO.CanGive
      (checkAllG (OleanReads.ofPath resolved) resolved nodes previous jobs budget) fs (.ok result)) :
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure sp fs #[r] m → IsModel V (model m) (moduleConstants sp fs m)) ∧
      (∀ m n m', InClosure sp fs #[r] m → Sees sp fs m n m' → model m n = model m' n) := by
  have hg := hgraph
  obtain ⟨_, _, run⟩ := hg
  obtain ⟨_, _, _, _, _, hresolved, hbare⟩ := Graph.graphOf_ok hsp run
  have hreads : OleanReads.Within fs fs (OleanReads.ofPath resolved) sp :=
    ⟨fun m => ModelIO.Within.of_sub (moduleImports_sub' hresolved hbare m)
        (moduleImports_within fs sp m),
      fun m level => ModelIO.Within.of_sub (readFiles_sub' hresolved hbare m level)
        (readFiles_within fs sp m level),
      fun part => ModelIO.Within.of_sub (readPartNames_sub' hresolved hbare part)
        (readPartNames_within fs sp part)⟩
  exact checkAllG_models V hsp hreads hgraph hwork

end WindowGraph
