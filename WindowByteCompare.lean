import Init

/-! A bounded chunk comparison shared by IO readers and the finite stream model.
The runtime state is a remaining byte count and the last-byte flag. -/
namespace WindowByteCompare

def block : Nat := 1024 * 1024

@[inline] private def step (remaining : Nat) (left right : ByteArray) :
    Option {next : Nat × Bool // next.1 < remaining} :=
  if h : 0 < left.size ∧ left.size ≤ remaining then
    if left == right then
      some ⟨(remaining - left.size, left[left.size-1]'(by omega) == 10), by omega⟩
    else none
  else none

@[specialize] private def loop [Monad m] (readLeft readRight : Nat → m ByteArray)
    (remaining : Nat) (endsInLF : Bool) : m (Option Bool) := do
  if remaining == 0 then return some endsInLF
  let left ← readLeft (min block remaining)
  let right ← readRight (min block remaining)
  match step remaining left right with
  | none => return none
  | some ⟨(next, endsInLF), _⟩ => loop readLeft readRight next endsInLF
termination_by remaining

@[inline] private def finish [Monad m] (readLeft readRight : Nat → m ByteArray)
    (leftEOF rightEOF endsInLF : Bool) : m (Option Bool) := do
  if leftEOF then
    unless (← readLeft 1).isEmpty do return none
  if rightEOF then
    unless (← readRight 1).isEmpty do return none
  return some endsInLF

/-- A successful result records the final byte of the common prefix. For a
zero-length prefix the flag is false. EOF can be required on either input. -/
@[inline] def compare [Monad m] (readLeft readRight : Nat → m ByteArray) (count : Nat)
    (leftEOF rightEOF : Bool) : m (Option Bool) := do
  let some endsInLF ← loop readLeft readRight count false | return none
  finish readLeft readRight leftEOF rightEOF endsInLF

/-- The finite stream model represents each queued short-read maximum as one
less than its byte count. A positive request therefore reads at least one byte
when the stream is nonempty. An empty queue uses the full requested count. -/
structure Stream where
  bytes : List UInt8
  cuts : List Nat := []

private def Stream.read (s : Stream) (count : Nat) : ByteArray × Stream :=
  let n := match s.cuts with
    | [] => count
    | c :: _ => min count (c+1)
  ((s.bytes.take n).toByteArray, ⟨s.bytes.drop n, s.cuts.tail⟩)

private abbrev Streams := Stream × Stream

private def readLeft (count : Nat) : StateM Streams ByteArray := fun (left, right) =>
  let (chunk, next) := left.read count
  (chunk, next, right)

private def readRight (count : Nat) : StateM Streams ByteArray := fun (left, right) =>
  let (chunk, next) := right.read count
  (chunk, left, next)

/-- Execute the same comparison loop on concrete finite streams, with independently
prescribed short reads on either side. -/
def modelCompare (left right : Stream) (count : Nat) (leftEOF rightEOF : Bool) :
    Option Bool × (Stream × Stream) :=
  compare readLeft readRight count leftEOF rightEOF (left, right)

private def lastLF (bytes : List UInt8) (fallback : Bool) : Bool :=
  (bytes.getLast?.map (· == 10)).getD fallback

private theorem lastLF_append (x y : List UInt8) (fallback : Bool) :
    lastLF (x ++ y) fallback = lastLF y (lastLF x fallback) := by
  cases hs : y.getLast? <;> simp [lastLF, List.getLast?_append, hs]

private theorem read_decomp (s : Stream) (n : Nat) :
    s.bytes = (s.read n).1.data.toList ++ (s.read n).2.bytes := by
  simp [Stream.read]

private theorem read_one_empty {s : Stream} (h : (s.read 1).1.isEmpty = true) :
    s.bytes = [] := by
  cases s with
  | mk bytes cuts =>
    cases bytes <;> cases cuts <;> simp_all [Stream.read, ByteArray.isEmpty]

private theorem lastLF_byteArray {xs : List UInt8} (h : 0 < xs.length) (fallback : Bool) :
    lastLF xs fallback = (xs.toByteArray[xs.toByteArray.size-1]! == 10) := by
  have hn : xs ≠ [] := by
    intro he
    simp [he] at h
  have hi : xs.toByteArray.size - 1 < xs.toByteArray.size := by
    simp
    omega
  rw [getElem!_pos xs.toByteArray (xs.toByteArray.size - 1) hi]
  simp [lastLF, List.getLast?_eq_some_getLast hn, List.getLast_eq_getElem]

private theorem step_sound {remaining : Nat} {x y : ByteArray}
    {next : {next : Nat × Bool // next.1 < remaining}}
    (h : step remaining x y = some next) :
    0 < x.size ∧ x.size ≤ remaining ∧ x = y ∧
      next.val.1 = remaining - x.size ∧ next.val.2 = (x[x.size-1]! == 10) := by
  unfold step at h
  split at h
  next hs =>
    split at h
    next he =>
      have ht := Option.some.inj h
      subst next
      rw [getElem!_pos x (x.size - 1) (by omega)]
      exact ⟨hs.1, hs.2, eq_of_beq he, rfl, rfl⟩
    next => contradiction
  next => contradiction

private theorem list_of_byteArray_size (x : ByteArray) : x.data.toList.length = x.size := by
  simp [ByteArray.size_data]

private theorem toByteArray_of_data (x : ByteArray) : x.data.toList.toByteArray = x := by
  apply ByteArray.ext
  rw [List.data_toByteArray, Array.toArray_toList]

private def Consumed (l r nl nr : Stream) (count : Nat) (initial final : Bool) : Prop :=
  ∃ common : List UInt8, common.length = count ∧
    l.bytes = common ++ nl.bytes ∧ r.bytes = common ++ nr.bytes ∧
    final = lastLF common initial

private theorem loop_model {count : Nat} {initial final : Bool} {l r nl nr : Stream}
    (h : loop readLeft readRight count initial (l, r) = (some final, nl, nr)) :
    Consumed l r nl nr count initial final := by
  rw [loop] at h
  by_cases hz : count = 0
  · subst count
    simp [pure, StateT.pure] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, rfl, rfl⟩
  · simp only [beq_iff_eq, hz, ite_false, readLeft, readRight, bind, StateT.bind] at h
    generalize hstep : step count (l.read (min block count)).1 (r.read (min block count)).1 =
      out at h
    cases out with
    | none =>
      cases h
    | some next =>
      let x := (l.read (min block count)).1
      have ⟨pos, bound, equal, remaining, newline⟩ := step_sound hstep
      have hxpos : 0 < x.size := pos
      have hxle : x.size ≤ count := bound
      have hxy : x = (r.read (min block count)).1 := equal
      have hrem : next.val.1 = count - x.size := remaining
      have hflag : next.val.2 = (x[x.size-1]! == 10) := newline
      obtain ⟨common, hlen, hl, hr, hf⟩ := loop_model h
      refine ⟨x.data.toList ++ common, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, list_of_byteArray_size, hlen, hrem]
        omega
      · rw [List.append_assoc, ← hl]
        exact read_decomp l _
      · rw [List.append_assoc, ← hr, hxy]
        exact read_decomp r _
      · have hxLF : lastLF x.data.toList initial = (x[x.size-1]! == 10) := by
          have hs : 0 < x.data.toList.length := by rwa [list_of_byteArray_size]
          simpa only [toByteArray_of_data] using lastLF_byteArray hs initial
        rw [lastLF_append, hxLF]
        rwa [hflag] at hf
termination_by count
decreasing_by exact next.property

private theorem finish_model {leftEOF rightEOF endsInLF final : Bool} {l r nl nr : Stream}
    (h : finish readLeft readRight leftEOF rightEOF endsInLF (l, r) = (some final, nl, nr)) :
    final = endsInLF ∧ (leftEOF = true → l.bytes = []) ∧ (rightEOF = true → r.bytes = []) := by
  cases leftEOF <;> cases rightEOF <;>
    by_cases hl : (l.read 1).1.isEmpty = true <;>
    by_cases hr : (r.read 1).1.isEmpty = true <;>
    simp_all [finish, readLeft, readRight, bind, StateT.bind, pure, StateT.pure] <;>
    cases h <;> simp_all <;> first
      | exact read_one_empty hl
      | exact read_one_empty hr
      | exact ⟨read_one_empty hl, read_one_empty hr⟩

/-- Success certifies that both inputs contain the requested number of bytes,
that their prefixes agree exactly, and that the returned flag identifies a
terminal LF in that prefix. A requested EOF establishes the input's full length.
The short-read schedules on the two sides can be arbitrary. -/
theorem modelCompare_sound {left right nl nr : Stream} {count : Nat}
    {leftEOF rightEOF final : Bool}
    (h : modelCompare left right count leftEOF rightEOF = (some final, nl, nr)) :
    left.bytes.take count = right.bytes.take count ∧
    (left.bytes.take count).length = count ∧
    final = ((left.bytes.take count).getLast? == some 10) ∧
    (leftEOF = true → left.bytes.length = count) ∧
    (rightEOF = true → right.bytes.length = count) := by
  simp only [modelCompare, compare, bind, StateT.bind] at h
  generalize hloop : loop readLeft readRight count false (left, right) = result at h
  obtain ⟨value, l, r⟩ := result
  cases value with
  | none => cases h
  | some endsInLF =>
    obtain ⟨common, hlen, hl, hr, hLF⟩ := loop_model hloop
    obtain ⟨hfinal, hleft, hright⟩ := finish_model h
    have htakeL : left.bytes.take count = common := by
      rw [hl, ← hlen, List.take_append_length]
    have htakeR : right.bytes.take count = common := by
      rw [hr, ← hlen, List.take_append_length]
    have hlast : lastLF common false = (common.getLast? == some 10) := by
      cases hs : common.getLast? <;> simp [lastLF, hs]
    refine ⟨htakeL.trans htakeR.symm, htakeL ▸ hlen, ?_, ?_, ?_⟩
    · rw [htakeL, hfinal, hLF, hlast]
    · intro he
      rw [hl, hleft he, List.append_nil, hlen]
    · intro he
      rw [hr, hright he, List.append_nil, hlen]

end WindowByteCompare
