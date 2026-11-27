import Init

/-! A resident worker keeps a private copy of the bytes from which its live certificate
was obtained. All successful comparisons read the bytes. File names, timestamps and
digests do not authorize reuse. -/
namespace WindowInputs
open System

structure Snapshot where
  solution : FilePath
  plan : FilePath
  sizes : List Nat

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

private def copyFile (src dst : FilePath) : IO Unit := do
  let input ← IO.FS.Handle.mk src .read
  let output ← IO.FS.Handle.mk dst .write
  repeat
    let chunk ← input.read block.toUSize
    if chunk.isEmpty then break
    output.write chunk
  output.flush

private def snapshot (solution plan fresh : FilePath) : IO Snapshot := do
  IO.FS.createDir fresh
  let dest := fresh / "plan"
  IO.FS.createDir dest
  copyFile (plan / "sizes") (dest / "sizes")
  let sizes ← readSizes dest
  for i in [:sizes.length] do
    let name := s!"{i}.plan"
    copyFile (plan / name) (dest / name)
  let input := fresh / "solution"
  copyFile solution input
  return ⟨input, dest, sizes⟩

/-- Compare exactly `count` bytes. An interior checkpoint must end in a newline on
disk: the parser can synthesize the last newline only at the end of a solution. -/
private def sameBytes (a b : FilePath) (count : Nat) (whole : Bool) : IO Bool := do
  let left ← IO.FS.Handle.mk a .read
  let right ← IO.FS.Handle.mk b .read
  let mut n := count
  let mut endsInLF := false
  while n > 0 do
    let len := (min block n).toUSize
    let x ← left.read len
    let y ← right.read len
    if x.isEmpty || x != y then return false
    endsInLF := x[x.size-1]! == 10
    n := n - x.size
  if whole then return (← left.read 1).isEmpty && (← right.read 1).isEmpty
  return endsInLF

private def sameFile (a b : FilePath) : IO Bool := do
  let size := (← a.metadata).byteSize
  if size != (← b.metadata).byteSize then return false
  sameBytes a b size.toNat true

private def samePlans (oldPlan newPlan : FilePath) (count : Nat) : IO Bool := do
  for i in [:count] do
    let name := s!"{i}.plan"
    unless ← sameFile (oldPlan / name) (newPlan / name) do return false
  return true

/-- Compare with our own independent snapshot before reusing a certificate. A miss
is checked from a fresh private copy, so changes to the caller's files between the
quick comparison and checking cannot carry a hit forward. The plan at the end of
the reused prefix affects only the next window; it is executed on the new input. -/
def select (previous : Option (Snapshot × Nat)) (solution plan freshDir : FilePath)
    (refresh : Bool) (windows : Option Nat) : IO Selection := do
  if !refresh then
    if let some (old, anchor) := previous then
      if anchor == anchorFor old.sizes windows &&
          (← sameFile (old.plan / "sizes") (plan / "sizes")) &&
          (← samePlans old.plan plan old.sizes.length) &&
          (← sameBytes old.solution solution old.sizes.sum true) then
        return .hit
  let next ← snapshot solution plan freshDir
  let nextAnchor := anchorFor next.sizes windows
  if nextAnchor > next.sizes.length then throw (IO.userError "checkpoint exceeds the number of windows")
  if !refresh then
    if let some (old, anchor) := previous then
      if anchor > 0 && anchor ≤ nextAnchor &&
          old.sizes.take anchor == next.sizes.take anchor &&
          (← samePlans old.plan next.plan (anchor-1)) &&
          (← sameBytes old.solution next.solution (old.sizes.take anchor).sum false) then
        return .resume next
  return .full next

end WindowInputs
