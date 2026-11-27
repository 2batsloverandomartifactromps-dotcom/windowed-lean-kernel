import Init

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
  | resume (snapshot : Snapshot)
  | full (snapshot : Snapshot)

private abbrev block := 1024 * 1024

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

/-- Compare exactly `count` bytes and report whether they end in a literal newline. -/
private def compareBytes (left right : IO.FS.Handle) (count : Nat) : IO (Option Bool) := do
  let mut remaining := count
  let mut endsInLF := false
  while remaining > 0 do
    let len := (min block remaining).toUSize
    let x ← left.read len
    let y ← right.read len
    if x.isEmpty || x != y then return none
    endsInLF := x[x.size-1]! == 10
    remaining := remaining - x.size
  return some endsInLF

private def hitMatches (old : Snapshot) (solution plan : FilePath) : IO Bool := do
  old.rewind
  for i in [:old.planLengths.size] do
    let incoming ← IO.FS.Handle.mk (planPath plan i) .read
    if (← compareBytes old.plans incoming old.planLengths[i]!).isNone ||
        !(← incoming.read 1).isEmpty then
      return false
  let incoming ← IO.FS.Handle.mk solution .read
  return (← compareBytes old.solution incoming old.sizes.sum).isSome &&
    (← old.solution.read 1).isEmpty && (← incoming.read 1).isEmpty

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

/-- A hit compares the files against the snapshot used to check the previous
certificate. On a miss, snapshot the current files before deciding whether to
reuse the prefix. The last plan in that prefix is executed on the new input
since its retirement decisions affect only the next window. -/
def select (previous : Option (Snapshot × Nat)) (solution plan : FilePath)
    (refresh : Bool) (windows : Option Nat) : IO Selection := do
  let sizes ← readSizes plan
  let nextAnchor := anchorFor sizes windows
  if nextAnchor > sizes.length then throw (IO.userError "checkpoint exceeds the number of windows")
  if let some (old, anchor) := previous then
    if !refresh && anchor == nextAnchor && old.sizes == sizes && (← hitMatches old solution plan) then
      return .hit
  let next ← snapshot solution plan sizes
  if let some (old, anchor) := previous then
    if !refresh && anchor > 0 && anchor ≤ nextAnchor && (← prefixMatches old next anchor) then
      return .resume next
  return .full next

end WindowInputs
