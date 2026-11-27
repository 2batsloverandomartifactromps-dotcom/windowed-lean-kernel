import WindowKernel
import LiveRoots
import WindowScan
import WindowInputs
import Lean.Data.Json
import ConLeche.Driver.Run
import ConLeche.Frontend.Prelude
import ConLeche.Verify.Cached.Justify
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.IsModelRecords

open ConLeche ConLeche.Frontend ConLeche.Cached WindowKernel

/-- Consecutive expression IDs in this window use an array. Older live roots use a
sparse table. Expressions are immutable; evicting a root preserves its shared children
as long as any retained term or environment entry references them. -/
structure InputTables where
  symbols : StateD := {}
  base : Nat := 0
  recent : Array Expr := #[]
  carried : LiveRoots := {}

@[inline] def InputTables.expr (s : @& InputTables) (i : Nat) : Except String Expr :=
  if i < s.base then
    match s.carried.find? i with
    | some e => .ok e
    | none => .error s!"evicted expression {i} is needed again"
  else
    match s.recent[i-s.base]? with
    | some e => .ok e
    | none => .error s!"undefined expression {i}"

@[inline] def InputTables.lookups (s : @& InputTables) : Lk String :=
  ⟨s.symbols.name, s.symbols.level, s.expr⟩

private def consume (s : InputTables) (r : LineRec) : Except String InputTables := do
  match r with
  | .expr i e =>
    if i != s.base+s.recent.size then throw s!"expected a fresh consecutive expression ID at {i}"
    let t ← exprOf s.lookups e
    return { s with recent := s.recent.push t }
  | .name i n => return { s with symbols := ← parseNameEntryD s.symbols i n }
  | .level i u => return { s with symbols := ← parseLevelEntryD s.symbols i u }
  | .decl d =>
    match ← declOf s.lookups d with
    | .inl pd => return { s with symbols := pushDecl s.symbols pd }
    | .inr v => throw s!"{v.toError}"
  | .header | .blank => return s

@[inline] private def pushRecentApp (base : Nat) (recent : Array Expr) (fn arg : Nat)
    (hf : fn - base < recent.size) (ha : arg - base < recent.size) : Array Expr :=
  recent.push (Expr.mkApp recent[fn - base] recent[arg - base])

private theorem consume_recentApp (s : InputTables) (i fn arg : Nat)
    (hi : i = s.base + s.recent.size) (hfn : s.base ≤ fn) (harg : s.base ≤ arg)
    (hf : fn - s.base < s.recent.size) (ha : arg - s.base < s.recent.size) :
    consume s (.expr i (.app fn arg)) =
      .ok { s with recent := pushRecentApp s.base s.recent fn arg hf ha } := by
  simp [consume, hi, exprOf, exprOfF, InputTables.lookups, InputTables.expr, pushRecentApp,
    Nat.not_lt_of_ge hfn, Nat.not_lt_of_ge harg, getElem?_pos, hf, ha]
  rfl

/-- Keep the recent array separate while scanning. Applications whose two children
are in that array use the same constructor as `consume`, with direct indexed reads. -/
private partial def scanWindow (b : @& ByteArray) (i stop : USize) (line : Nat)
    (symbols : StateD) (base : Nat) (recent : Array Expr) (carried : LiveRoots) :
    Except String (Nat × InputTables) := do
  if i >= stop then return (line, ⟨symbols, base, recent, carried⟩)
  if let .found id fn arg j _ := scanCanonicalApp b i then
    if line == 0 then throw s!"misplaced record at line {line+1}"
    if j == 0 || j <= i || j > stop then throw s!"unterminated line at {line+1}"
    if h : id = base + recent.size ∧ base ≤ fn ∧ base ≤ arg ∧
        fn - base < recent.size ∧ arg - base < recent.size then
      let recent := pushRecentApp base recent fn arg h.2.2.2.1 h.2.2.2.2
      return ← scanWindow b j stop (line+1) symbols base recent carried
    match consume ⟨symbols, base, recent, carried⟩ (.expr id (.app fn arg)) with
    | .error msg => throw s!"line {line+1}: {msg}"
    | .ok s => return ← scanWindow b j stop (line+1) s.symbols s.base s.recent s.carried
  match scanLineFwd b i with
  | .err e => throw s!"line {line+1}: {e.render}"
  | .ok r j =>
    if !r.placed (line == 0) then throw s!"misplaced record at line {line+1}"
    if j == 0 || j <= i || j > stop then throw s!"unterminated line at {line+1}"
    match consume ⟨symbols, base, recent, carried⟩ r with
    | .error msg => throw s!"line {line+1}: {msg}"
    | .ok s => scanWindow b j stop (line+1) s.symbols s.base s.recent s.carried

private def word (b : @& ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*b[i+1]!.toNat + 65536*b[i+2]!.toNat + 16777216*b[i+3]!.toNat

private def retire (s : InputTables) (plan : ByteArray) : Except String InputTables := do
  if plan.size < 4 || plan.size % 4 != 0 then throw "invalid retirement plan size"
  let drops := word plan 0
  if drops >= plan.size / 4 then throw "invalid retirement count"
  let mut carried := s.carried
  for j in [1:drops+1] do
    carried := carried.erase (word plan (4*j))
  for j in [drops+1:plan.size/4] do
    let id := word plan (4*j)
    if id < s.base then throw "retention ID outside the current window"
    let some e := s.recent[id-s.base]? | throw "retention ID beyond the input"
    carried := carried.insert id e
  return { symbols := { s.symbols with decls := #[] }, base := s.base+s.recent.size, carried }

/-- One past the last newline in a fresh read. Search only the new bytes,
including when a single export record spans many reads. -/
private def completeEnd (b : @& ByteArray) (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 => if b[i]! == 10 then i+1 else completeEnd b i

private partial def readRows (h : IO.FS.Handle) (remaining line : Nat) (last : Bool)
    (st : InputTables) (tailBytes : ByteArray := .empty) : IO (Nat × InputTables) := do
  let chunk ← h.read (min remaining (4*1024*1024)).toUSize
  if chunk.isEmpty then throw (IO.userError "truncated solution window")
  let remaining := remaining - chunk.size
  let chunk ← if remaining == 0 && chunk[chunk.size-1]! != 10 then
      if last then pure (chunk.push 10)
      else throw (IO.userError "plan ends a window inside a record")
    else pure chunk
  let endPos := completeEnd chunk chunk.size
  if endPos == 0 then
    return ← readRows h remaining line last st (tailBytes ++ chunk)
  let suffix := chunk.extract endPos chunk.size
  let data := if tailBytes.isEmpty then chunk else tailBytes ++ chunk
  let (next, parsed) ← IO.ofExcept (scanWindow data 0 (data.size-suffix.size).toUSize line
    st.symbols st.base st.recent st.carried)
  if remaining == 0 then return (next, parsed)
  readRows h remaining next last parsed suffix

private def readWindow (h : IO.FS.Handle) (plan : System.FilePath) (w size line : Nat)
    (last : Bool) (st : InputTables) : IO (Nat × InputTables × Array Declaration) := do
  if size == 0 then throw (IO.userError "empty window")
  let (next, parsed) ← readRows h size line last st
  let records := parsed.symbols.decls
  let records ← if w == 0 then do
      let pre ← IO.ofExcept (builtinPreludeE.mapError (fun e => toString e.1))
      pure (preparePrelude pre records)
    else pure records
  let st ← IO.ofExcept (retire parsed (← IO.FS.readBinFile (plan / s!"{w}.plan")))
  return (next, st, records)

private structure SolutionAnchor where
  windows : Nat
  cert : Certified

private structure CheckedSolution where
  finished : Finished
  anchor : Option SolutionAnchor

/-- Reconstruct parser state from the matching prefix, then extend its certificate
with the newly checked windows. The declaration arrays stay local to each window. -/
private def checkSolution (sol plan : System.FilePath) (workers : Nat)
    (sizes : List Nat) (keep : Option Nat := none) (resume : Option SolutionAnchor := none) :
    IO CheckedSolution := do
  let h ← IO.FS.Handle.mk sol .read
  let total := sizes.length
  let initial := resume.getD ⟨0, WindowKernel.empty⟩
  let skip := initial.windows
  if let some anchor := keep then
    unless skip ≤ anchor && anchor ≤ total do throw (IO.userError "invalid anchor window count")
  let mut st : InputTables := {}
  let mut cert := initial.cert
  let mut kept := if keep == some skip then some initial else none
  let mut replayed := 0
  let mut readMs := 0
  let mut prepareMs := 0
  let mut checkMs := 0
  let mut line := 0
  let mut w := 0
  for size in sizes do
    let start ← IO.monoMsNow
    let (next, fresh, records) ← readWindow h plan w size line (w+1 == total) st
    st := fresh
    let readAt ← IO.monoMsNow
    readMs := readMs + (readAt - start)
    if w < skip then
      replayed := replayed + records.size
      if w+1 == skip && replayed != cert.count then
        throw (IO.userError "cached declaration count does not match the replayed prefix")
    else
      let prepared := prepare cert records
      if keep.isNone then
        -- These references can live until process exit in the one-shot checker.
        Driver.markShared prepared.env.consts
        Driver.markShared prepared.env.tables
      let indexedAt ← IO.monoMsNow
      let checked ← checkPreparedExtensionIO records prepared workers
      cert := checked.certified
      prepareMs := prepareMs + (indexedAt - readAt)
      checkMs := checkMs + ((← IO.monoMsNow) - indexedAt)
    line := next
    w := w+1
    if keep == some w && w != skip then
      kept := some ⟨w, cert⟩
    if w == 1 || w % 25 == 0 || w == total then
      let progress := if w ≤ skip then s!"replayed {replayed}" else s!"checked {cert.count}"
      IO.eprintln s!"window {w}/{total}, {progress} declarations, {st.carried.size} carried expression IDs"
  if (← IO.getEnv "WINDOW_PROFILE") == some "1" then
    IO.eprintln s!"solution phase ms: read+retire={readMs} index+mark={prepareMs} check={checkMs}"
  unless (← h.read 1).isEmpty do throw (IO.userError "plan ends before the solution")
  return ⟨cert.finish, kept⟩

private def compareChallenge (s : Finished) (raw : Array Declaration) (persistent : Bool) :
    IO (PLift ((checkDeclsWith .verified pins limit raw (some s.env)).isOk = true)) := do
  let side := sideRecords (some s.env) raw
  let jobs ← if persistent then Driver.Jobs.build side (some s.env)
    else pure ⟨(buildIndex side).freeze, rfl, solutionOf (some s.env) side, rfl⟩
  let t ← IO.monoMsNow
  let result ← Driver.checkDeclsIO .verified limit (← IO.getStderr) .off t t t 4 jobs
    (sideRecords_idem _ _)
  match result with
  | .error (e, k) => throw (IO.userError s!"challenge declaration {k}: {e}")
  | .ok ⟨witness⟩ =>
    return ⟨by
      obtain ⟨env, pass⟩ := witness
      have hp : checkDeclsWith .verified pins limit raw (some s.env) = .ok env := by
        simpa [checkDeclsWith, side, sideRecords_idem] using pass
      rw [hp]; rfl⟩

/-- The runtime stores only the report fields. A successful result carries a proof
about the independent challenge bytes supplied to this function. -/
structure Receipt (bytes : ByteArray) where
  count : Nat
  targets : Array String
  sound : ∃ parsed, parseBytes bytes = .ok parsed ∧
    ∀ (V : Type u) [SetTheory V], ∃ model, IsModel V model (· ∈ constantsOf parsed.decls.toList)

private def verifyFinishedBytesWith (cert : Finished) (bytes : ByteArray) (persistent : Bool) :
    IO (Receipt.{u} bytes) := do
  match hp : parseBytes bytes with
  | .error (e, k) => throw (IO.userError s!"challenge at line {k}: {e}")
  | .ok c =>
    let pre ← IO.ofExcept (builtinPreludeE.mapError (fun e => toString e.1))
    let records := preparePrelude pre c.decls
    let ⟨pass⟩ ← compareChallenge cert records persistent
    let targets := records.filterMap fun d =>
      if (justifiable (sideRecord d)).isSome then some (declCLabel d) else none
    return ⟨c.decls.size, targets, by
      refine ⟨c, hp, ?_⟩
      intro V inst
      obtain ⟨model, hm⟩ := cert.challengeModel V records pass
      refine ⟨model, hm.anti fun ci hci => ?_⟩
      obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hci
      exact mem_constantsOf.2 ⟨d, Array.mem_toList_iff.2
        (mem_preparePrelude (pre := pre) (Array.mem_toList_iff.1 hd)), hc⟩⟩

def verifyFinishedBytes (cert : Finished) (bytes : ByteArray) : IO (Receipt.{u} bytes) :=
  verifyFinishedBytesWith cert bytes true

def verifyBytes (cert : Certified) (bytes : ByteArray) : IO (Receipt.{u} bytes) :=
  verifyFinishedBytes cert.finish bytes

/-- The private worker keeps one checked prefix, the whole solution's ordered
environment, and the snapshot from which they were checked. -/
private structure ResidentSolution where
  dir : System.FilePath
  input : WindowInputs.Snapshot
  checked : CheckedSolution

private structure WorkerRequest where
  challenge : System.FilePath
  solution : System.FilePath
  plan : System.FilePath
  refresh : Bool
  windows : Option Nat

private def WorkerRequest.parse (line : String) : Except String WorkerRequest := do
  let json ← Lean.Json.parse line
  let challenge := System.FilePath.mk (← json.getObjValAs? String "challenge")
  let solution := System.FilePath.mk (← json.getObjValAs? String "solution")
  let plan := System.FilePath.mk (← json.getObjValAs? String "plan")
  unless challenge.isAbsolute && solution.isAbsolute && plan.isAbsolute do
    throw "worker requires absolute paths"
  let mode ← json.getObjValAs? String "mode"
  unless mode == "auto" || mode == "full" do
    throw "invalid worker mode"
  let windows ← match json.getObjVal? "windows" with
    | .ok value => Lean.fromJson? value
    | .error _ => pure none
  return ⟨challenge, solution, plan, mode == "full", windows⟩

private def removeSnapshot (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then IO.FS.removeDirAll dir

private def removePrevious (previous : Option ResidentSolution) : IO Unit :=
  previous.forM fun old => removeSnapshot old.dir

/-- Keep byte matching and certificate use inside the worker. The client selects
either automatic reuse or a full refresh. -/
private def selectSolution (request : WorkerRequest) (workers : Nat)
    (previous : Option ResidentSolution) (freshDir : System.FilePath) :
    IO (ResidentSolution × Nat) := do
  let prior := previous.bind fun old =>
    old.checked.anchor.map fun anchor => (old.input, anchor.windows)
  match ← WindowInputs.select prior request.solution request.plan freshDir
      request.refresh request.windows with
  | .hit =>
    let some old := previous | throw (IO.userError "no checked solution to reuse")
    return (old, old.checked.finished.count)
  | .resume snap =>
    let some old := previous | throw (IO.userError "no checked prefix to resume")
    let some anchor := old.checked.anchor | throw (IO.userError "no checked prefix to resume")
    removeSnapshot old.dir
    let keep := WindowInputs.anchorFor snap.sizes request.windows
    let reused := anchor.cert.count
    let checked ← checkSolution snap.solution snap.plan workers snap.sizes (some keep) (some anchor)
    return (⟨freshDir, snap, checked⟩, reused)
  | .full snap =>
    removePrevious previous
    let keep := WindowInputs.anchorFor snap.sizes request.windows
    let checked ← checkSolution snap.solution snap.plan workers snap.sizes (some keep)
    return (⟨freshDir, snap, checked⟩, 0)

private def WorkerRequest.run (request : WorkerRequest) (workers : Nat)
    (previous : Option ResidentSolution) (freshDir : System.FilePath) :
    IO (Lean.Json × ResidentSolution) := do
  let (solution, reused) ← selectSolution request workers previous freshDir
  let cert := solution.checked.finished
  let receipt ← verifyFinishedBytesWith.{0} cert (← IO.FS.readBinFile request.challenge) false
  let anchorWindows := (solution.checked.anchor.map (·.windows)).getD 0
  return (Lean.Json.mkObj [
    ("ok", Lean.toJson true),
    ("count", Lean.toJson cert.count),
    ("challengeCount", Lean.toJson receipt.count),
    ("targets", Lean.toJson receipt.targets),
    ("reused", Lean.toJson reused),
    ("anchorWindows", Lean.toJson anchorWindows)], solution)

private def respond (line : String) (workers : Nat) (freshDir : System.FilePath)
    (state : IO.Ref (Option ResidentSolution)) : IO Lean.Json := do
  let previous ← state.get
  state.set none
  let oldDir := previous.map (·.dir)
  try
    let request ← IO.ofExcept (WorkerRequest.parse line)
    let (reply, solution) ← request.run workers previous freshDir
    state.set (some solution)
    return reply
  catch error =>
    oldDir.forM removeSnapshot
    removeSnapshot freshDir
    return Lean.Json.mkObj [("ok", Lean.toJson false), ("message", Lean.toJson (toString error))]

private partial def workerLoop (input output : IO.FS.Stream) (workers : Nat)
    (root : System.FilePath) (state : IO.Ref (Option ResidentSolution)) (request : Nat) :
    IO UInt32 := do
  let line ← input.getLine
  if line.isEmpty then return 0
  let reply ← respond line workers (root / s!"request-{request}") state
  output.putStrLn reply.compress
  output.flush
  workerLoop input output workers root state (request+1)

private def worker (workers : Nat) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let state ← IO.mkRef none
  IO.FS.withTempDir fun root => workerLoop input output workers root state 0

def main (args : List String) : IO UInt32 := do
  let workers := max 1 (((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 4)
  if args == ["--worker"] then return ← worker workers
  let [challenge, solution, plan] := args | do
    IO.eprintln "usage: window-check CHALLENGE.ndjson SOLUTION.ndjson PLAN_DIR"
    return 2
  let cert := (← checkSolution solution plan workers (← WindowInputs.readSizes plan)).finished
  let receipt ← verifyFinishedBytes.{0} cert (← IO.FS.readBinFile challenge)
  IO.println s!"accepted {cert.count} solution declarations and {receipt.count} challenge declarations"
  for name in receipt.targets do IO.println s!"justified {name}"
  return 0
