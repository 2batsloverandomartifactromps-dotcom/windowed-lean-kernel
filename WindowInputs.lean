import WindowByteCompare

/-! The resident worker holds two unlinked, read-only files containing the exact
solution bytes and the concatenated retirement plans used to check its certificate.
The in-memory manifest gives their window boundaries. -/
namespace WindowInputs
open System

structure Snapshot where
  solution : IO.FS.Handle
  plans : IO.FS.Handle
  sizes : List Nat
  planLengths : Array Nat

def anchorFor (sizes : List Nat) (windows : Option Nat) : Nat :=
  windows.getD (sizes.length - 1)

def readSizes (plan : FilePath) : IO (List Nat) := do
  let raw ← IO.FS.readFile (plan / "sizes")
  raw.trimAscii.toString.splitOn "\n" |>.mapM fun s => do
    let some n := s.toNat? | throw (IO.userError "invalid window size")
    if n == 0 then throw (IO.userError "empty window")
    return n

inductive Selection where
  | hit
  | resume (snapshot : Snapshot) (positionedAtAnchor : Bool)
  | full (sizes : List Nat)
  | fullSnapshot (snapshot : Snapshot)

structure Previous where
  snapshot : Snapshot
  anchor : Nat
  parserReady : Bool

private abbrev block := WindowByteCompare.block
/-- Limit reparsing alongside a live certificate when the parser cannot continue. -/
def canReparse (sizes : List Nat) (anchor : Nat) : Bool :=
  (sizes.take anchor).sum ≤ 128 * block

private def planPath (plan : FilePath) (i : Nat) : FilePath := plan / s!"{i}.plan"

private def spool (fill : IO.FS.Handle → IO α) : IO (IO.FS.Handle × α) := do
  let (writer, path) ← IO.FS.createTempFile
  let reader ← try IO.FS.Handle.mk path .read finally IO.FS.removeFile path
  let data ← fill writer
  writer.flush
  return (reader, data)

/-- Capture the actual response, including a short read, before returning it
to the parser. EOF returns an empty response and contributes no bytes. -/
@[inline] def teeRead [Monad m] (read : ρ → m ByteArray) (write : ByteArray → m Unit)
    (request : ρ) : m ByteArray :=
  read request >>= fun raw => write raw >>= fun _ => pure raw

/-- Each scripted response is a raw chunk, an empty EOF, or a read error.
The script allows arbitrary short reads independently of request widths. -/
structure TeeTrace where
  responses : List (Except String ByteArray)
  captured : List UInt8 := []

private abbrev TraceM := StateT TeeTrace (Except String)

private def traceRead (_ : USize) : TraceM ByteArray := fun trace =>
  match trace.responses with
  | [] => .ok (.empty, trace)
  | .error e :: _ => .error e
  | .ok bytes :: rest => .ok (bytes, { trace with responses := rest })

private def traceWrite (bytes : ByteArray) : TraceM Unit := fun trace =>
  .ok ((), { trace with captured := trace.captured ++ bytes.data.toList })

def modelTee : List USize → TeeTrace → Except String (List ByteArray × TeeTrace)
  | [], initial => .ok ([], initial)
  | request :: requests, initial =>
    teeRead traceRead traceWrite request initial >>= fun (chunk, next) =>
      modelTee requests next >>= fun (chunks, final) =>
        .ok (chunk :: chunks, final)

private theorem teeStep_capture {request : USize} {initial next : TeeTrace} {bytes : ByteArray}
    (h : teeRead traceRead traceWrite request initial = .ok (bytes, next)) :
    next.captured = initial.captured ++ bytes.data.toList := by
  rcases hr : initial.responses with _ | ⟨response, rest⟩
  · simp [teeRead, bind, pure, traceRead, traceWrite, StateT.bind, StateT.pure,
      Except.bind, Except.pure, hr] at h
    obtain ⟨rfl, rfl⟩ := h
    change initial.captured = initial.captured ++ []
    simp
  · cases response with
    | error e => simp [teeRead, bind, traceRead, StateT.bind, Except.bind, hr] at h
    | ok actual =>
      simp [teeRead, bind, pure, traceRead, traceWrite, StateT.bind, StateT.pure,
        Except.bind, Except.pure, hr] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- For every successful sequence of reads, the raw input presented to the
consumer is exactly the sequence appended to the snapshot. -/
theorem modelTee_capture {requests : List USize} {initial next : TeeTrace} {chunks : List ByteArray}
    (h : modelTee requests initial = .ok (chunks, next)) :
    next.captured = initial.captured ++ chunks.flatMap (·.data.toList) := by
  induction requests generalizing initial chunks next with
  | nil =>
    simp [modelTee] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons request requests ih =>
    rw [modelTee] at h
    cases hread : teeRead traceRead traceWrite request initial with
    | error e => simp [hread, bind, Except.bind] at h
    | ok read =>
      obtain ⟨bytes, middle⟩ := read
      simp only [hread, bind, Except.bind] at h
      cases htail : modelTee requests middle with
      | error e => simp [htail] at h
      | ok rest =>
        obtain ⟨more, final⟩ := rest
        simp [htail] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih htail, teeStep_capture hread, List.flatMap_cons, List.append_assoc]

private def copyTo (path : FilePath) (output : IO.FS.Handle) : IO Nat := do
  let input ← IO.FS.Handle.mk path .read
  let mut size := 0
  repeat
    let chunk ← input.read block.toUSize
    if chunk.isEmpty then break
    output.write chunk
    size := size + chunk.size
  return size

private def snapshot (solution plan : FilePath) (sizes : List Nat) : IO Snapshot := do
  let (solution, _) ← spool (copyTo solution)
  let (plans, lengths) ← spool fun output => do
    let mut lengths := #[]
    for i in [:sizes.length] do
      lengths := lengths.push (← copyTo (planPath plan i) output)
    return lengths
  return ⟨solution, plans, sizes, lengths⟩

/-- Check the input as it is copied. The snapshot escapes only after the check
returns and both private writers have flushed. -/
def checkAndSnapshot (solution plan : FilePath) (sizes : List Nat)
    (check : (USize → IO ByteArray) → (Nat → IO ByteArray) → IO α) :
    IO (Snapshot × α) := do
  let input ← IO.FS.Handle.mk solution .read
  let count := sizes.length
  let (solution, plans, lengths, checked) ← spool fun solutionWriter => do
    spool fun planWriter => do
      let lengths ← IO.mkRef (#[] : Array Nat)
      let readPlan := fun i => do
        let next := (← lengths.get).size
        unless i == next && i < count do
          throw (IO.userError "retirement plans must be captured in window order")
        let bytes ← teeRead (fun () => IO.FS.readBinFile (planPath plan i)) planWriter.write ()
        lengths.modify (·.push bytes.size)
        return bytes
      let checked ← check (teeRead input.read solutionWriter.write) readPlan
      let lengths ← lengths.get
      unless lengths.size == count do
        throw (IO.userError "incomplete retirement plan snapshot")
      return (lengths, checked)
  return (⟨solution, plans, sizes, lengths⟩, checked)

private def regularPlans (plan : FilePath) (count : Nat) : IO Bool := do
  for i in [:count] do
    let regular ← try pure ((← (planPath plan i).metadata).type == .file) catch _ => pure false
    if !regular then return false
  return true

def Snapshot.rewind (s : Snapshot) : IO Unit := do
  s.solution.rewind
  s.plans.rewind

/-- Called in window order after rewinding the packed plans. -/
def Snapshot.readPlan (s : Snapshot) (i : Nat) : IO ByteArray := do
  let some length := s.planLengths[i]? | throw (IO.userError "missing retirement plan")
  let mut data := ByteArray.empty
  while data.size < length do
    let chunk ← s.plans.read (length - data.size).toUSize
    if chunk.isEmpty then throw (IO.userError "truncated retirement plan")
    data := if data.isEmpty then chunk else data ++ chunk
  return data

private def compareBytes (left right : IO.FS.Handle) (count : Nat)
    (leftEOF := false) (rightEOF := false) : IO (Option Bool) :=
  WindowByteCompare.compare (fun n => left.read n.toUSize) (fun n => right.read n.toUSize)
    count leftEOF rightEOF

private def hitMatches (old : Snapshot) (solution plan : FilePath) : IO Bool := do
  if (← solution.metadata).type != .file then return false
  old.rewind
  for i in [:old.planLengths.size] do
    let path := planPath plan i
    if (← path.metadata).type != .file then return false
    let incoming ← IO.FS.Handle.mk path .read
    if (← compareBytes old.plans incoming old.planLengths[i]! (rightEOF := true)).isNone then
      return false
  let incoming ← IO.FS.Handle.mk solution .read
  return (← compareBytes old.solution incoming old.sizes.sum true true).isSome

private def prefixMatches (old next : Snapshot) (anchor : Nat) : IO Bool := do
  let prefixSizes := old.sizes.take anchor
  if prefixSizes != next.sizes.take anchor then return false
  let lengths := old.planLengths.toList.take (anchor-1)
  if lengths != next.planLengths.toList.take (anchor-1) then return false
  old.rewind
  next.rewind
  if (← compareBytes old.plans next.plans lengths.sum).isNone then return false
  -- An interior checkpoint cannot rely on the parser synthesizing a final newline.
  return (← compareBytes old.solution next.solution prefixSizes.sum) == some true

/-- Called after a matching prefix has positioned both packed plan files immediately
before the anchor's last retirement plan. A match consumes that plan as well. -/
private def anchorPlanMatches (old next : Snapshot) (anchor : Nat) : IO Bool := do
  let some length := old.planLengths[anchor - 1]? | return false
  unless next.planLengths[anchor - 1]? == some length do return false
  return (← compareBytes old.plans next.plans length).isSome

/-- A hit compares the files against the snapshot used to check the previous
certificate. A positioned resume also matches the last prefix plan and leaves
the new handles at the start of the suffix. A small prefix can be replayed when
the parser checkpoint is unavailable. Large prefixes use a full check in that
case to avoid duplicating their parsed objects alongside the old certificate. -/
def select (previous : Option Previous) (solution plan : FilePath)
    (refresh : Bool) (windows : Option Nat) : IO Selection := do
  let sizes ← readSizes plan
  let nextAnchor := anchorFor sizes windows
  if nextAnchor > sizes.length then throw (IO.userError "checkpoint exceeds the number of windows")
  if let some ⟨old, anchor, _⟩ := previous then
    if !refresh && anchor == nextAnchor && old.sizes == sizes then
      if ← hitMatches old solution plan then return .hit
  if let some ⟨old, anchor, parserReady⟩ := previous then
    let replay := canReparse sizes anchor
    if !refresh && anchor > 0 && anchor ≤ nextAnchor && (parserReady || replay) &&
        old.sizes.take anchor == sizes.take anchor then
      let next ← snapshot solution plan sizes
      if ← prefixMatches old next anchor then
        if parserReady then
          if ← anchorPlanMatches old next anchor then return .resume next true
        if replay then return .resume next false
      return .fullSnapshot next
  -- A non-regular plan may be supplied by a producer that waits for the
  -- entire solution stream to be read before opening its next file.
  if ← regularPlans plan sizes.length then return .full sizes
  return .fullSnapshot (← snapshot solution plan sizes)

end WindowInputs
