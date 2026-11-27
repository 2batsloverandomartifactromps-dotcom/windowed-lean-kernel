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
  | full (snapshot : Snapshot)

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
  let next ← snapshot solution plan sizes
  if let some ⟨old, anchor, parserReady⟩ := previous then
    let replay := canReparse sizes anchor
    if !refresh && anchor > 0 && anchor ≤ nextAnchor && (parserReady || replay) then
      if ← prefixMatches old next anchor then
        if parserReady then
          if ← anchorPlanMatches old next anchor then return .resume next true
        if replay then return .resume next false
  return .full next

end WindowInputs
