import ConLeche.Frontend.ExportC

namespace WindowKernel
open ConLeche.Frontend

private theorem inBounds_of_byte {b : ByteArray} {i : USize} {c : UInt8}
    (hc : byteAt b i = c) (hn : c ≠ 0) : i < b.usize := by
  by_cases h : i < b.usize
  · exact h
  · exact False.elim (hn (hc.symm.trans (dite_eq_right h)))

private theorem notWs_of_nonzero {b : ByteArray} {i : USize} {c : UInt8}
    (hc : byteAt b i = c) (hw : isWs c = false) : skipWs b i = i := by
  rw [skipWs]
  split
  · rename_i hb
    rw [byteAt, dite_eq_left hb] at hc
    simp [hc, hw]
  · rfl

private theorem usize_plus_one_gt {b : ByteArray} {i : USize}
    (hi : i < b.usize) : i < i + 1 := by
  rw [USize.lt_iff_toNat_lt, usizeStep b i hi]
  omega

private theorem skipDigits_stop {b : ByteArray} {i : USize}
    (h : isDigit (byteAt b i) = false) : skipDigits b i = i := by
  rw [skipDigits]
  split
  · rename_i hb
    rw [byteAt, dite_eq_left hb] at h
    simp [h]
  · rfl

private theorem readNat64_stop (b : ByteArray) (i : USize) (acc : UInt64) :
    readNat64 b i i acc = acc := by
  rw [readNat64]
  split <;> simp

/-- The low four bits hold the width (zero requests the general scanner).
The rest hold the value. Its proof is erased, so the loop returns one machine word. -/
private structure Number (b : ByteArray) (start : USize) where
  packed : UInt64
  sound : packed % 16 ≠ 0 →
    let next := start + (packed % 16).toUSize
    start < next ∧ numEnd b start = next ∧ readNatAt b start next = (packed / 16).toNat

@[inline] private def numberPacked {b : ByteArray} {start next : USize} {width value : UInt64}
    (hwidth : width.toNat ≤ 10) (hvalue : value.toNat < 10^10)
    (pos : next.toNat = start.toNat + width.toNat)
    (hend : skipDigits b start = next) (hval : readNat64 b start next 0 = value) :
    Number b start :=
  if ha : start < next then
    if hz : byteAt b start == 48 && next != start + 1 then ⟨0, by simp⟩
    else ⟨value * 16 + width, by
      have hbits : (value * 16 + width).toNat = 16 * value.toNat + width.toNat := by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
        omega
      have hmod : (value * 16 + width) % 16 = width := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_mod, hbits]
        change (16 * value.toNat + width.toNat) % 16 = width.toNat
        omega
      have hdiv : ((value * 16 + width) / 16).toNat = value.toNat := by
        rw [UInt64.toNat_div, hbits]
        change (16 * value.toNat + width.toNat) / 16 = value.toNat
        omega
      have hnext : start + width.toUSize = next := by
        apply USize.toNat_inj.mp
        have hw : width.toUSize.toNat = width.toNat := by
          rw [UInt64.toNat_toUSize]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hwidth
            (Nat.lt_of_lt_of_le (by decide : 10 < 2^32) USize.le_size))
        rw [USize.toNat_add, hw, ← pos, Nat.mod_eq_of_lt next.toNat_lt_size]
      intro _
      dsimp only
      rw [hmod, hdiv, hnext]
      have hn : next ≠ start := fun h => by simp [h] at ha
      have hle := USize.le_of_lt ha
      have hs : next - start ≤ 18 := by
        rw [USize.le_iff_toNat_le, USize.toNat_sub_of_le next start hle]
        rw [show (18 : USize).toNat = 18 from USize.toNat_ofNat_of_lt_32 (by decide)]
        omega
      exact ⟨ha, by simp [numEnd, hend, hn, hz], by simp [readNatAt, hs, hval]⟩⟩
  else ⟨0, by simp⟩

private def scanDigits (b : @& ByteArray) (start i : USize) (acc width : UInt64)
    (hwidth : width.toNat ≤ 10) (hacc : acc.toNat < 10^width.toNat)
    (pos : i.toNat = start.toNat + width.toNat)
    (end_eq : skipDigits b start = skipDigits b i)
    (value_eq : ∀ e, i ≤ e → readNat64 b start e 0 = readNat64 b i e acc) :
    Number b start :=
  if h : i < b.usize then
    let c := b.uget i (usizeInBounds b i h)
    if hd : isDigit c = true then
      if hw : width < 10 then
        let next := i + 1
        let value := acc * 10 + (c - 48).toUInt64
        have hroom : width.toNat < 10 := UInt64.lt_iff_toNat_lt.mp hw
        have hwidth' : (width + 1).toNat = width.toNat + 1 := by
          simp only [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow]
          omega
        have hbound : 10^width.toNat ≤ 10^10 := Nat.pow_le_pow_right (by decide) hwidth
        have hdigit : (c - 48).toUInt64.toNat < 10 := by
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
          rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ hd.1]
          have := UInt8.le_iff_toNat_le.mp hd.2
          change c.toNat ≤ 57 at this
          change c.toNat - 48 < 10
          omega
        scanDigits b start next value (width + 1)
          (by rw [hwidth']; omega)
          (by
            rw [hwidth', Nat.pow_succ]
            simp only [value, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Nat.reducePow]
            have hd : (10 : UInt64).toNat = 10 := rfl
            omega)
          (by rw [usizeStep b i h, hwidth']; omega)
          (by rw [end_eq, skipDigits, dite_eq_left h, ite_eq_left hd])
          (by
            intro e he
            have hi := USize.lt_of_lt_of_le (usize_plus_one_gt h) he
            rw [value_eq e (USize.le_of_lt hi), readNat64, dite_eq_left h, ite_eq_left hi])
      else ⟨0, by simp⟩
    else
      numberPacked hwidth (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hwidth)) pos
        (end_eq.trans (skipDigits_stop (by rw [byteAt, dite_eq_left h]; simpa using hd)))
        ((value_eq i (USize.le_refl _)).trans (readNat64_stop b i acc))
  else
    numberPacked hwidth (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) hwidth)) pos
      (end_eq.trans (skipDigits_stop (by rw [byteAt, dite_eq_right h]; decide)))
      ((value_eq i (USize.le_refl _)).trans (readNat64_stop b i acc))
termination_by 10 - width.toNat
decreasing_by
  rw [hwidth']
  omega

@[inline] private def scanNumberScalar (b : @& ByteArray) (i : USize) : Number b i :=
  scanDigits b i i 0 0 (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)

private theorem get_eq_byteAt {b : ByteArray} {i : USize} (hi : i < b.usize) :
    b.uget i (usizeInBounds b i hi) = byteAt b i := by
  rw [byteAt, dite_eq_left hi]

private theorem keyEnd_char {b : ByteArray} {i : USize} {c : UInt8}
    (hc : byteAt b i = c) (hn : c ≠ 0) (hquote : (c == 34) = false)
    (hvalid : (decide (c < 32) || c == 92) = false) :
    keyEnd b i = keyEnd b (i + 1) := by
  have hi := inBounds_of_byte hc hn
  rw [keyEnd, dite_eq_left hi, get_eq_byteAt hi, hc]
  simp [hquote, hvalid]

private theorem keyEnd_quote {b : ByteArray} {i : USize}
    (h : byteAt b i = 34) : keyEnd b i = i := by
  have hi := inBounds_of_byte h (by decide)
  rw [keyEnd, dite_eq_left hi, get_eq_byteAt hi, h]
  rfl

private theorem number_notWs {b : ByteArray} {i e : USize}
    (h : numEnd b i = e) (ha : i < e) : skipWs b i = i := by
  have hd : isDigit (byteAt b i) = true := by
    cases hd : isDigit (byteAt b i) with
    | true => rfl
    | false =>
      have he : i = e := by simpa [numEnd, skipDigits_stop hd] using h
      exact False.elim (by simp [← he] at ha)
  apply notWs_of_nonzero rfl
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
  simp only [isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro he <;> rw [he] at hd
  · exact (by decide : ¬ 48 ≤ 32) hd.1
  · exact (by decide : ¬ 48 ≤ 9) hd.1
  · exact (by decide : ¬ 48 ≤ 13) hd.1

@[inline] private def room (b : @& ByteArray) (i dist : USize) : Bool :=
  i ≤ b.usize && dist < b.usize - i

private theorem room_nat {b : ByteArray} {i dist : USize}
    (h : room b i dist = true) : i.toNat + dist.toNat < b.usize.toNat := by
  simp only [room, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi := USize.le_iff_toNat_le.mp h.1
  have hd := USize.lt_iff_toNat_lt.mp h.2
  rw [USize.toNat_sub_of_le _ _ h.1] at hd
  omega

private theorem offset_nat {b : ByteArray} {i dist : USize}
    (h : i.toNat + dist.toNat < b.usize.toNat) :
    (i + dist).toNat = i.toNat + dist.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h b.usize.toNat_lt_size)

private theorem offset_lt {b : ByteArray} {i a d : USize}
    (hd : i.toNat + d.toNat < b.usize.toNat) (h : a.toNat < d.toNat) :
    i + a < i + d := by
  rw [USize.lt_iff_toNat_lt, offset_nat hd,
    offset_nat (show i.toNat + a.toNat < b.usize.toNat by omega)]
  omega

private theorem nonzero_of_lt {i j : USize} (h : i < j) : j ≠ 0 := by
  intro he
  simp [he] at h

private theorem add_sub_offset (p n : USize) : p + (1 + n) - (p + 1) = n := by
  rw [← USize.add_assoc, USize.add_comm (p + 1), USize.add_sub_cancel]

private theorem usize_literal_add (n m : Nat) :
    (OfNat.ofNat n : USize) + OfNat.ofNat m = OfNat.ofNat (n + m) :=
  USize.toBitVec_inj.1 (BitVec.ofNat_add_ofNat n m)

private theorem usize_literal_nat (n : Nat) (h : n < 4294967296) :
    (OfNat.ofNat n : USize).toNat = n := USize.toNat_ofNat_of_lt_32 h

private theorem usize_literal (n : Nat) : USize.ofNat n = OfNat.ofNat n := rfl

private structure ExactKey (b : ByteArray) (p q v : USize) (kind : Key) : Prop where
  quote : byteAt b p = 34
  end_eq : keyEnd b (p + 1) = q
  end_nonzero : q ≠ 0
  value_eq : valueAt b p q = v
  advances : p < v
  key_eq : keyAt b p (q - (p + 1)) = kind

private theorem keyValue {b : ByteArray} {p q : USize}
    (hc : byteAt b (q + 1) = 58) (hv : skipWs b (q + 1 + 1) = q + 1 + 1) :
    valueAt b p q = q + 1 + 1 := by
  simpa [valueAt, notWs_of_nonzero hc (by decide), hc] using hv

private theorem knownKey3 {b : ByteArray} {i : USize} {kind : Key}
    {a c d : UInt8}
    (h : byteAt b i = 34) (ha : byteAt b (i + 1) = a)
    (hc : byteAt b (i + 2) = c) (hd : byteAt b (i + 3) = d)
    (hq : byteAt b (i + 4) = 34) (hcolon : byteAt b (i + 5) = 58)
    (hw : skipWs b (i + 6) = i + 6)
    (hroom : i.toNat + 6 < b.usize.toNat)
    (hvalid : ∀ x ∈ [a, c, d], x ≠ 0 ∧ (x == 34) = false ∧
      (decide (x < 32) || x == 92) = false)
    (hk : keyAt b i 3 = kind) : ExactKey b i (i + 4) (i + 6) kind := by
  have ha' := hvalid a (by simp)
  have hc' := hvalid c (by simp)
  have hd' := hvalid d (by simp)
  have hroom' : i.toNat + (4 : USize).toNat < b.usize.toNat := by
    rw [usize_literal_nat 4 (by decide)]
    omega
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := keyEnd_char ha ha'.1 ha'.2.1 ha'.2.2
    have h2 := keyEnd_char hc hc'.1 hc'.2.1 hc'.2.2
    have h3 := keyEnd_char hd hd'.1 hd'.2.1 hd'.2.2
    rw [USize.add_assoc, usize_literal_add 1 1] at h1
    rw [USize.add_assoc, usize_literal_add 2 1] at h2
    rw [USize.add_assoc, usize_literal_add 3 1] at h3
    exact h1.trans (h2.trans (h3.trans (keyEnd_quote hq)))
  · apply nonzero_of_lt (i := i + 0)
    exact offset_lt hroom' (by rw [usize_literal_nat 0 (by decide), usize_literal_nat 4 (by decide)]; decide)
  · have h := keyValue (b := b) (p := i) (q := i + 4)
    simp only [USize.add_assoc, usize_literal_add 4 1, usize_literal_add 5 1, Nat.reduceAdd] at h
    exact h hcolon hw
  · simpa only [USize.add_zero] using
      (offset_lt (a := 0) (d := 6) (by rwa [usize_literal_nat 6 (by decide)])
        (by rw [usize_literal_nat 0 (by decide), usize_literal_nat 6 (by decide)]; decide))
  · have h := add_sub_offset i 3
    rw [usize_literal_add 1 3] at h
    rw [h]
    exact hk

private theorem knownKey2 {b : ByteArray} {i : USize} {kind : Key} {a c : UInt8}
    (h : byteAt b i = 34) (ha : byteAt b (i + 1) = a)
    (hc : byteAt b (i + 2) = c) (hq : byteAt b (i + 3) = 34)
    (hcolon : byteAt b (i + 4) = 58) (hw : skipWs b (i + 5) = i + 5)
    (hroom : i.toNat + 5 < b.usize.toNat)
    (hvalid : ∀ x ∈ [a, c], x ≠ 0 ∧ (x == 34) = false ∧
      (decide (x < 32) || x == 92) = false)
    (hk : keyAt b i 2 = kind) : ExactKey b i (i + 3) (i + 5) kind := by
  have ha' := hvalid a (by simp)
  have hc' := hvalid c (by simp)
  have hroom' : i.toNat + (3 : USize).toNat < b.usize.toNat := by
    rw [usize_literal_nat 3 (by decide)]
    omega
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := keyEnd_char ha ha'.1 ha'.2.1 ha'.2.2
    have h2 := keyEnd_char hc hc'.1 hc'.2.1 hc'.2.2
    rw [USize.add_assoc, usize_literal_add 1 1] at h1
    rw [USize.add_assoc, usize_literal_add 2 1] at h2
    exact h1.trans (h2.trans (keyEnd_quote hq))
  · apply nonzero_of_lt (i := i + 0)
    exact offset_lt hroom' (by rw [usize_literal_nat 0 (by decide), usize_literal_nat 3 (by decide)]; decide)
  · have h := keyValue (b := b) (p := i) (q := i + 3)
    simp only [USize.add_assoc, usize_literal_add 3 1, usize_literal_add 4 1, Nat.reduceAdd] at h
    exact h hcolon hw
  · simpa only [USize.add_zero] using
      (offset_lt (a := 0) (d := 5) (by rwa [usize_literal_nat 5 (by decide)])
        (by rw [usize_literal_nat 0 (by decide), usize_literal_nat 5 (by decide)]; decide))
  · have h := add_sub_offset i 2
    rw [usize_literal_add 1 2] at h
    rw [h]
    exact hk

private theorem unequal_of_lt {i j : USize} (h : i < j) : j ≠ i := by
  intro he
  simp [he] at h

private theorem scanApp_arg {b : ByteArray} {p q v e : USize} {arg : Nat}
    (key : ExactKey b p q v .kArg) (ha : v < e) (he : numEnd b v = e)
    (hv : readNatAt b v e = arg) :
    scanAppExprLoop b p true 0 0 0 = scanAppExprLoop b e false 1 arg 0 := by
  have h := inBounds_of_byte key.quote (by decide)
  rw [scanAppExprLoop, dite_eq_left h, get_eq_byteAt h, key.quote]
  simp +decide [key.end_eq, key.end_nonzero, key.value_eq, unequal_of_lt key.advances,
    key.key_eq, he, hv, unequal_of_lt ha, USize.lt_trans key.advances ha]

private theorem scanApp_fn {b : ByteArray} {p q v e : USize} {arg fn : Nat}
    (key : ExactKey b p q v .kFn) (ha : v < e) (he : numEnd b v = e)
    (hv : readNatAt b v e = fn) :
    scanAppExprLoop b p true 1 arg 0 = scanAppExprLoop b e false 3 arg fn := by
  have h := inBounds_of_byte key.quote (by decide)
  rw [scanAppExprLoop, dite_eq_left h, get_eq_byteAt h, key.quote]
  simp +decide [key.end_eq, key.end_nonzero, key.value_eq, unequal_of_lt key.advances,
    key.key_eq, he, hv, unequal_of_lt ha, USize.lt_trans key.advances ha]

private theorem scanApp_comma {b : ByteArray} {p : USize} {arg : Nat}
    (hc : byteAt b p = 44) :
    scanAppExprLoop b p false 1 arg 0 = scanAppExprLoop b (p + 1) true 1 arg 0 := by
  have h := inBounds_of_byte hc (by decide)
  rw [scanAppExprLoop, dite_eq_left h, get_eq_byteAt h, hc]
  rfl

private theorem scanApp_close {b : ByteArray} {p : USize} {arg fn : Nat}
    (hc : byteAt b p = 125) :
    scanAppExprLoop b p false 3 arg fn = .ok (.app fn arg) (p + 1) := by
  have h := inBounds_of_byte hc (by decide)
  rw [scanAppExprLoop, dite_eq_left h, get_eq_byteAt h, hc]
  rfl

private theorem scanLine_app {b : ByteArray} {p q v e : USize} {fn arg : Nat}
    (key : ExactKey b p q v .kApp) (ha : v < e)
    (hscan : scanAppExpr b v = .ok (.app fn arg) e) :
    scanLineLoop b p true 0 0 .absent = scanLineLoop b e false 0 0 (.expr (.app fn arg)) := by
  have h := inBounds_of_byte key.quote (by decide)
  rw [scanLineLoop.eq_def b p, dite_eq_left h, get_eq_byteAt h, key.quote]
  simp +decide [key.end_eq, key.end_nonzero, key.value_eq, unequal_of_lt key.advances,
    key.key_eq, hscan, USize.lt_trans key.advances ha]

private theorem scanLine_ie {b : ByteArray} {p q v e : USize} {fn arg id : Nat}
    (key : ExactKey b p q v .kIe) (ha : v < e) (he : numEnd b v = e)
    (hv : readNatAt b v e = id) :
    scanLineLoop b p true 0 0 (.expr (.app fn arg)) =
      scanLineLoop b e false 3 id (.expr (.app fn arg)) := by
  have h := inBounds_of_byte key.quote (by decide)
  rw [scanLineLoop.eq_def b p, dite_eq_left h, get_eq_byteAt h, key.quote]
  simp +decide [key.end_eq, key.end_nonzero, key.value_eq, unequal_of_lt key.advances,
    key.key_eq, he, hv, unequal_of_lt ha, USize.lt_trans key.advances ha]

private theorem scanLine_comma {b : ByteArray} {p : USize} {fn arg : Nat}
    (hc : byteAt b p = 44) :
    scanLineLoop b p false 0 0 (.expr (.app fn arg)) =
      scanLineLoop b (p + 1) true 0 0 (.expr (.app fn arg)) := by
  have h := inBounds_of_byte hc (by decide)
  rw [scanLineLoop.eq_def b p, dite_eq_left h, get_eq_byteAt h, hc]
  rfl

private theorem scanLine_close {b : ByteArray} {p : USize} {id fn arg : Nat}
    (hc : byteAt b p = 125) :
    scanLineLoop b p false 3 id (.expr (.app fn arg)) = .ok (.expr id (.app fn arg)) (p + 1) := by
  have h := inBounds_of_byte hc (by decide)
  rw [scanLineLoop.eq_def b p, dite_eq_left h, get_eq_byteAt h, hc]
  rfl

private theorem keyAt_app {b : ByteArray} {p : USize}
    (h1 : byteAt b (p + 1) = 97) (h2 : byteAt b (p + 2) = 112)
    (h3 : byteAt b (p + 3) = 112) : keyAt b p 3 = .kApp := by
  simp +decide [keyAt, lit2, USize.add_assoc, usize_literal_add 1 1, usize_literal_add 2 1,
    h1, h2, h3]

private theorem keyAt_arg {b : ByteArray} {p : USize}
    (h1 : byteAt b (p + 1) = 97) (h2 : byteAt b (p + 2) = 114)
    (h3 : byteAt b (p + 3) = 103) : keyAt b p 3 = .kArg := by
  simp +decide [keyAt, lit2, USize.add_assoc, usize_literal_add 1 1, usize_literal_add 2 1,
    h1, h2, h3]

private theorem keyAt_fn {b : ByteArray} {p : USize}
    (h1 : byteAt b (p + 1) = 102) (h2 : byteAt b (p + 2) = 110) :
    keyAt b p 2 = .kFn := by
  simp +decide [keyAt, lit1, USize.add_assoc, usize_literal_add 1 1, h1, h2]

private theorem keyAt_ie {b : ByteArray} {p : USize}
    (h1 : byteAt b (p + 1) = 105) (h2 : byteAt b (p + 2) = 101) :
    keyAt b p 2 = .kIe := by
  simp +decide [keyAt, lit1, USize.add_assoc, usize_literal_add 1 1, h1, h2]

private theorem subroom {b : ByteArray} {p : USize} {a d : Nat}
    (hd : p.toNat + (a + d) < b.usize.toNat) (ha : a < 4294967296) :
    (p + OfNat.ofNat a).toNat + d < b.usize.toNat := by
  have h : p.toNat + (OfNat.ofNat a : USize).toNat < b.usize.toNat := by
    rw [usize_literal_nat a ha]
    omega
  rw [offset_nat h, usize_literal_nat a ha]
  omega

private theorem blockIndex {b : ByteArray} {p : USize} {n offset k : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296) (hk : offset + k ≤ n) :
    p + offset.toUSize + k.toUSize < b.usize := by
  have hr := room_nat h
  rw [show n.toUSize.toNat = n from usize_literal_nat n hn] at hr
  rw [USize.add_assoc, show offset.toUSize + k.toUSize = (offset + k).toUSize from
    usize_literal_add offset k, USize.lt_iff_toNat_lt]
  have hnat : (offset+k).toUSize.toNat = offset+k := usize_literal_nat _ (by omega)
  have hfit : p.toNat + (offset+k).toUSize.toNat < b.usize.toNat := by omega
  rw [offset_nat hfit]
  exact hfit

@[inline] private def blockByte (b : @& ByteArray) (p : USize) (offset k : Nat) {n : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296 := by decide)
    (hk : offset + k ≤ n := by decide) : UInt8 :=
  b.uget (p + offset.toUSize + k.toUSize) (usizeInBounds b _ (blockIndex h hn hk))

private theorem blockByte_eq (b : ByteArray) (p : USize) (offset k : Nat) {n : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296) (hk : offset + k ≤ n) :
    blockByte b p offset k h hn hk = byteAt b (p + offset.toUSize + k.toUSize) :=
  get_eq_byteAt (blockIndex h hn hk)

/-- Combine four byte comparisons into one little-endian word comparison. -/
@[inline] private def fourBytes (a b c d : UInt8) : UInt32 :=
  a.toUInt32 + 256 * b.toUInt32 + 65536 * c.toUInt32 + 16777216 * d.toUInt32

private theorem fourBytes_nat (a b c d : UInt8) :
    (fourBytes a b c d).toNat = a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  simp only [fourBytes, UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem fourBytes_eq {a b c d e f g h : UInt8} :
    fourBytes a b c d = fourBytes e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro hw
    have eq := UInt32.toNat_inj.mpr hw
    rw [fourBytes_nat, fourBytes_nat] at eq
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    have he := e.toNat_lt
    have hf := f.toNat_lt
    have hg := g.toNat_lt
    have hh := h.toNat_lt
    have ed : d.toNat = h.toNat := by omega
    have ec : c.toNat = g.toNat := by omega
    have eb : b.toNat = f.toNat := by omega
    exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp eb,
      UInt8.toNat_inj.mp ec, UInt8.toNat_inj.mp ed⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[inline] private def blockWord (b : @& ByteArray) (p : USize) (offset : Nat) {n : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296 := by decide)
    (hk : offset + 3 ≤ n := by decide) : UInt32 :=
  fourBytes (blockByte b p offset 0 h hn (by omega)) (blockByte b p offset 1 h hn (by omega))
    (blockByte b p offset 2 h hn (by omega)) (blockByte b p offset 3 h hn hk)

@[inline] private def maxDigit (a b : UInt8) : UInt8 :=
  if a < b then b else a

private theorem maxDigit_lt (a b : UInt8) :
    maxDigit a b < 10 ↔ a < 10 ∧ b < 10 := by
  unfold maxDigit
  split <;> simp only [UInt8.lt_iff_toNat_lt] at * <;> omega

/-- Subtract ASCII zero from each byte. The subtraction wraps for
bytes below zero, so all four differences fit in `0..9` exactly when
their maximum does. -/
@[inline] private def fourDigitBytes (a b c d : UInt8) : Bool :=
  maxDigit (maxDigit (a - 48) (b - 48)) (maxDigit (c - 48) (d - 48)) < 10

private theorem fourDigitBytes_true {a b c d : UInt8}
    (h : fourDigitBytes a b c d = true) :
    a - 48 < 10 ∧ b - 48 < 10 ∧ c - 48 < 10 ∧ d - 48 < 10 := by
  simpa only [fourDigitBytes, decide_eq_true_eq, maxDigit_lt, and_assoc] using h

private theorem isDigit_of_difference {c : UInt8} (h : c - 48 < 10) : isDigit c = true := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_sub, Nat.reducePow] at h
  have hc := c.toNat_lt
  change c.toNat < 256 at hc
  change (256 - 48 + c.toNat) % 256 < 10 at h
  change 48 ≤ c.toNat ∧ c.toNat ≤ 57
  omega

@[inline] private def appendDigit (acc : UInt64) (c : UInt8) : UInt64 :=
  acc * 10 + (c - 48).toUInt64

@[inline] private def appendFourDigits (acc : UInt64) (a b c d : UInt8) : UInt64 :=
  appendDigit (appendDigit (appendDigit (appendDigit acc a) b) c) d

private theorem appendDigit_lt {acc : UInt64} {c : UInt8} {bound : Nat}
    (hacc : acc.toNat < bound) (hbound : bound ≤ 10^9) (hc : c - 48 < 10) :
    (appendDigit acc c).toNat < bound * 10 := by
  rw [UInt8.lt_iff_toNat_lt] at hc
  change (c - 48).toNat < 10 at hc
  simp only [appendDigit, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64,
    UInt64.reduceToNat, Nat.reducePow]
  omega

private theorem appendFourDigits_lt {acc : UInt64} {a b c d : UInt8} {bound : Nat}
    (hacc : acc.toNat < bound) (hbound : bound ≤ 10^6)
    (hs : fourDigitBytes a b c d = true) :
    (appendFourDigits acc a b c d).toNat < bound * 10000 := by
  obtain ⟨ha, hb, hc, hd⟩ := fourDigitBytes_true hs
  have h1 := appendDigit_lt hacc (by omega) ha
  have h2 := appendDigit_lt h1 (by omega) hb
  have h3 := appendDigit_lt h2 (by omega) hc
  have h4 := appendDigit_lt h3 (by omega) hd
  simpa only [appendFourDigits, Nat.mul_assoc, Nat.reduceMul] using h4

private theorem digitBlockStep {b : ByteArray} {p : USize} {n off k : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296) (hk : off + k ≤ n)
    (hc : blockByte b p off k h hn hk - 48 < 10) :
    skipDigits b (p + off.toUSize + k.toUSize) =
      skipDigits b (p + off.toUSize + (k+1).toUSize) ∧
    ∀ e acc, p + off.toUSize + k.toUSize < e →
      readNat64 b (p + off.toUSize + k.toUSize) e acc =
        readNat64 b (p + off.toUSize + (k+1).toUSize) e
          (appendDigit acc (blockByte b p off k h hn hk)) := by
  have hi := blockIndex h hn hk
  have hd := isDigit_of_difference hc
  change isDigit (b.uget _ (usizeInBounds b _ hi)) = true at hd
  have hs : p + off.toUSize + k.toUSize + 1 = p + off.toUSize + (k+1).toUSize := by
    rw [USize.add_assoc]
    congr 1
    exact usize_literal_add k 1
  refine ⟨?_, ?_⟩
  · rw [skipDigits, dite_eq_left hi, ite_eq_left hd, hs]
  · intro e acc he
    rw [readNat64, dite_eq_left hi, ite_eq_left he, hs]
    rfl

private theorem fourDigitBlock {b : ByteArray} {p : USize} {n off : Nat}
    (h : room b p n.toUSize = true) (hn : n < 4294967296) (hk : off + 4 ≤ n)
    (hs : fourDigitBytes (blockByte b p off 0 h hn (by omega))
      (blockByte b p off 1 h hn (by omega)) (blockByte b p off 2 h hn (by omega))
      (blockByte b p off 3 h hn (by omega)) = true) :
    skipDigits b (p + off.toUSize) = skipDigits b (p + off.toUSize + 4) ∧
    ∀ e acc, p + off.toUSize + 4 ≤ e →
      readNat64 b (p + off.toUSize) e acc = readNat64 b (p + off.toUSize + 4) e
        (appendFourDigits acc (blockByte b p off 0 h hn (by omega))
          (blockByte b p off 1 h hn (by omega)) (blockByte b p off 2 h hn (by omega))
          (blockByte b p off 3 h hn (by omega))) := by
  obtain ⟨ha, hb, hc, hd⟩ := fourDigitBytes_true hs
  obtain ⟨s0, r0⟩ := digitBlockStep h hn (k := 0) (by omega) ha
  obtain ⟨s1, r1⟩ := digitBlockStep h hn (k := 1) (by omega) hb
  obtain ⟨s2, r2⟩ := digitBlockStep h hn (k := 2) (by omega) hc
  obtain ⟨s3, r3⟩ := digitBlockStep h hn (k := 3) (by omega) hd
  simp only [Nat.reduceAdd, Nat.toUSize, usize_literal, USize.add_zero] at s0 s1 s2 s3 r0 r1 r2 r3
  refine ⟨s0.trans (s1.trans (s2.trans s3)), ?_⟩
  intro e acc he
  have hx : (p + off.toUSize).toNat + (4 : USize).toNat < b.usize.toNat := by
    rw [usize_literal_nat 4 (by decide)]
    apply subroom (a := off)
    · have hr := room_nat h
      rw [show n.toUSize.toNat = n from usize_literal_nat n hn] at hr
      omega
    · omega
  have hlt (k : USize) (hk : k.toNat < (4 : USize).toNat) := USize.lt_of_lt_of_le (offset_lt hx hk) he
  have h0 := hlt 0 (by rw [usize_literal_nat 0 (by decide), usize_literal_nat 4 (by decide)]; decide)
  have h1 := hlt 1 (by rw [usize_literal_nat 1 (by decide), usize_literal_nat 4 (by decide)]; decide)
  have h2 := hlt 2 (by rw [usize_literal_nat 2 (by decide), usize_literal_nat 4 (by decide)]; decide)
  have h3 := hlt 3 (by rw [usize_literal_nat 3 (by decide), usize_literal_nat 4 (by decide)]; decide)
  simp only [Nat.toUSize, usize_literal, USize.add_zero] at h0 h1 h2 h3 ⊢
  rw [r0 e _ h0, r1 e _ h1, r2 e _ h2, r3 e _ h3]
  rfl

/-- Scan up to two four-byte digit prefixes. The existing loop handles
the remaining digits, including the leading-zero and width checks. -/
@[inline] private def scanNumber (b : @& ByteArray) (i : USize) : Number b i :=
  if h : room b i 8 = true then
    let digit0 := blockByte b i 0 0 h
    let digit1 := blockByte b i 0 1 h
    let digit2 := blockByte b i 0 2 h
    let digit3 := blockByte b i 0 3 h
    if h4 : fourDigitBytes digit0 digit1 digit2 digit3 = true then
      let acc := appendFourDigits 0 digit0 digit1 digit2 digit3
      have proofs := fourDigitBlock h (by decide) (off := 0) (by decide) h4
      have skip4 : skipDigits b i = skipDigits b (i + 4) := by
        simpa only [Nat.toUSize, usize_literal, USize.add_zero] using proofs.1
      have read4 (pos : USize) (hp : i + 4 ≤ pos) :
          readNat64 b i pos 0 = readNat64 b (i + 4) pos acc := by
        have hp' : i + (0 : Nat).toUSize + 4 ≤ pos := by
          simpa only [Nat.toUSize, usize_literal, USize.add_zero] using hp
        simpa only [Nat.toUSize, usize_literal, USize.add_zero] using proofs.2 pos 0 hp'
      have hr := room_nat h
      have hacc : acc.toNat < 10^4 :=
        appendFourDigits_lt (bound := 1) (by decide) (by decide) h4
      let digit4 := blockByte b i 4 0 h
      let digit5 := blockByte b i 4 1 h
      let digit6 := blockByte b i 4 2 h
      let digit7 := blockByte b i 4 3 h
      if h8 : fourDigitBytes digit4 digit5 digit6 digit7 = true then
        have ⟨skip8, read8⟩ := fourDigitBlock h (by decide) (off := 4) (by decide) h8
        have hskip8 : skipDigits b (i + 4) = skipDigits b (i + 8) := by
          simpa only [Nat.toUSize, usize_literal, USize.add_assoc, usize_literal_add 4 4] using skip8
        scanDigits b i (i + 8) (appendFourDigits acc digit4 digit5 digit6 digit7) 8 (by decide)
          (appendFourDigits_lt (bound := 10^4) hacc (by decide) h8)
          (by rw [offset_nat hr, usize_literal_nat 8 (by decide)]; rfl)
          (skip4.trans hskip8)
          (by
            intro pos hp
            have hp8 : i + 4 + 4 ≤ pos := by
              simpa only [USize.add_assoc, usize_literal_add 4 4] using hp
            have hp4 : i + 4 ≤ pos := USize.le_trans (USize.le_of_lt
              (offset_lt (a := 4) hr (by
                rw [usize_literal_nat 4 (by decide), usize_literal_nat 8 (by decide)]
                decide))) hp
            rw [read4 pos hp4]
            simpa only [Nat.toUSize, usize_literal, USize.add_assoc, usize_literal_add 4 4] using
              read8 pos acc hp8)
      else
        scanDigits b i (i + 4) acc 4 (by decide) hacc
          (by
            have hr4 : i.toNat + (4 : USize).toNat < b.usize.toNat := by
              rw [usize_literal_nat 8 (by decide)] at hr
              rw [usize_literal_nat 4 (by decide)]
              omega
            rw [offset_nat hr4, usize_literal_nat 4 (by decide)]
            rfl)
          skip4
          (fun pos hp => read4 pos hp)
    else scanNumberScalar b i
  else scanNumberScalar b i

@[inline] private def appStart (b : @& ByteArray) (p : USize) (h : room b p 14 = true) : Bool :=
  -- {"app":{"arg":
  blockWord b p 1 h == fourBytes 34 97 112 112 &&
  blockByte b p 0 0 h == 123 &&
  blockByte b p 1 4 h == 34 && blockByte b p 1 5 h == 58 &&
  blockByte b p 7 0 h == 123 &&
    (blockWord b p 8 h == fourBytes 34 97 114 103 &&
     blockByte b p 8 4 h == 34 && blockByte b p 8 5 h == 58)

@[inline] private def appFn (b : @& ByteArray) (p : USize) (h : room b p 6 = true) : Bool :=
  -- ,"fn":
  blockByte b p 0 0 h == 44 &&
    (blockWord b p 1 h == fourBytes 34 102 110 34 && blockByte b p 1 4 h == 58)

@[inline] private def appId (b : @& ByteArray) (p : USize) (h : room b p 7 = true) : Bool :=
  -- },"ie":
  (blockByte b p 0 0 h == 125 && blockByte b p 0 1 h == 44) &&
    (blockWord b p 2 h == fourBytes 34 105 101 34 && blockByte b p 2 4 h == 58)

private theorem appStart_sound {b : ByteArray} {p e : USize}
    (hroom : room b p 14 = true) (hbytes : appStart b p hroom = true)
    (ha : p + 14 < e) (he : numEnd b (p + 14) = e) :
    byteAt b p = 123 ∧ byteAt b (p + 7) = 123 ∧
      ExactKey b (p + 1) (p + 1 + 4) (p + 7) .kApp ∧
      ExactKey b (p + 8) (p + 8 + 4) (p + 14) .kArg := by
  simp only [appStart, blockWord, fourBytes_eq, blockByte_eq, Nat.toUSize, usize_literal,
    USize.add_zero, Bool.and_eq_true, beq_iff_eq] at hbytes
  obtain ⟨⟨⟨⟨⟨hApp, h0⟩, hq'⟩, hc⟩, h7⟩, hArg⟩ := hbytes
  obtain ⟨hq, h1, h2, h3⟩ := hApp
  obtain ⟨⟨⟨hq2, h1', h2', h3'⟩, hq2'⟩, hc2⟩ := hArg
  have hr := room_nat hroom
  rw [usize_literal_nat 14 (by decide)] at hr
  refine ⟨h0, h7, ?_, ?_⟩
  · have hw := notWs_of_nonzero h7 (by decide)
    have hw' : skipWs b (p + 1 + 6) = p + 1 + 6 := by
      rwa [USize.add_assoc, usize_literal_add 1 6]
    have hk := knownKey3 hq h1 h2 h3 hq' hc hw'
      (subroom (b := b) (p := p) (a := 1) (d := 6) (by omega) (by decide))
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide)
      (keyAt_app h1 h2 h3)
    rw [USize.add_assoc (b := (1 : USize)) (c := (6 : USize)), usize_literal_add 1 6] at hk
    exact hk
  · have hw := number_notWs he ha
    have hw' : skipWs b (p + 8 + 6) = p + 8 + 6 := by
      rwa [USize.add_assoc, usize_literal_add 8 6]
    have hk := knownKey3 hq2 h1' h2' h3' hq2' hc2 hw'
      (subroom (b := b) (p := p) (a := 8) (d := 6) (by omega) (by decide))
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> decide)
      (keyAt_arg h1' h2' h3')
    rw [USize.add_assoc (b := (8 : USize)) (c := (6 : USize)), usize_literal_add 8 6] at hk
    exact hk

private theorem appFn_sound {b : ByteArray} {p e : USize}
    (hroom : room b p 6 = true) (hbytes : appFn b p hroom = true)
    (ha : p + 6 < e) (he : numEnd b (p + 6) = e) :
    byteAt b p = 44 ∧ ExactKey b (p + 1) (p + 1 + 3) (p + 6) .kFn := by
  simp only [appFn, blockWord, fourBytes_eq, blockByte_eq, Nat.toUSize, usize_literal,
    USize.add_zero, Bool.and_eq_true, beq_iff_eq] at hbytes
  obtain ⟨hc, hFn⟩ := hbytes
  obtain ⟨⟨hq, h1, h2, hq'⟩, hcolon⟩ := hFn
  have hr := room_nat hroom
  rw [usize_literal_nat 6 (by decide)] at hr
  have hw := number_notWs he ha
  have hw' : skipWs b (p + 1 + 5) = p + 1 + 5 := by
    rwa [USize.add_assoc, usize_literal_add 1 5]
  have hk := knownKey2 hq h1 h2 hq' hcolon hw'
    (subroom (b := b) (p := p) (a := 1) (d := 5) (by omega) (by decide))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> decide)
    (keyAt_fn h1 h2)
  rw [USize.add_assoc (b := (1 : USize)) (c := (5 : USize)), usize_literal_add 1 5] at hk
  exact ⟨hc, hk⟩

private theorem appId_sound {b : ByteArray} {p e : USize}
    (hroom : room b p 7 = true) (hbytes : appId b p hroom = true)
    (ha : p + 7 < e) (he : numEnd b (p + 7) = e) :
    byteAt b p = 125 ∧ byteAt b (p + 1) = 44 ∧
      ExactKey b (p + 2) (p + 2 + 3) (p + 7) .kIe := by
  simp only [appId, blockWord, fourBytes_eq, blockByte_eq, Nat.toUSize, usize_literal,
    USize.add_zero, Bool.and_eq_true, beq_iff_eq] at hbytes
  obtain ⟨⟨hclose, hc⟩, hId⟩ := hbytes
  obtain ⟨⟨hq, h1, h2, hq'⟩, hcolon⟩ := hId
  have hr := room_nat hroom
  rw [usize_literal_nat 7 (by decide)] at hr
  have hw := number_notWs he ha
  have hw' : skipWs b (p + 2 + 5) = p + 2 + 5 := by
    rwa [USize.add_assoc, usize_literal_add 2 5]
  have hk := knownKey2 hq h1 h2 hq' hcolon hw'
    (subroom (b := b) (p := p) (a := 2) (d := 5) (by omega) (by decide))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> decide)
    (keyAt_ie h1 h2)
  rw [USize.add_assoc (b := (2 : USize)) (c := (5 : USize)), usize_literal_add 2 5] at hk
  exact ⟨hclose, hc, hk⟩

private theorem canonicalApp_sound {b : ByteArray} {p a f e : USize} {arg fn id : Nat}
    (hrStart : room b p 14 = true) (hstart : appStart b p hrStart = true)
    (ha : p + 14 < a) (hea : numEnd b (p + 14) = a) (hva : readNatAt b (p + 14) a = arg)
    (hrFn : room b a 6 = true) (hfn : appFn b a hrFn = true)
    (hf : a + 6 < f) (hef : numEnd b (a + 6) = f) (hvf : readNatAt b (a + 6) f = fn)
    (hrId : room b f 7 = true) (hid : appId b f hrId = true)
    (hi : f + 7 < e) (hei : numEnd b (f + 7) = e) (hvi : readNatAt b (f + 7) e = id)
    (hend : lit2 b e 125 10 = true) :
    scanLineFwd b p = .ok (.expr id (.app fn arg)) (e + 1 + 1) := by
  obtain ⟨hopen, happ, appKey, argKey⟩ := appStart_sound hrStart hstart ha hea
  obtain ⟨hcomma, fnKey⟩ := appFn_sound hrFn hfn hf hef
  obtain ⟨hclose, hcomma', idKey⟩ := appId_sound hrId hid hi hei
  obtain ⟨he, hn⟩ := (show byteAt b e = 125 ∧ byteAt b (e + 1) = 10 by
    simpa only [lit2, Bool.and_eq_true, beq_iff_eq] using hend)
  have happScan : scanAppExpr b (p + 7) = .ok (.app fn arg) (f + 1) := by
    unfold scanAppExpr
    simp only [happ, beq_self_eq_true, ite_true, USize.add_assoc, usize_literal_add 7 1,
      Nat.reduceAdd]
    rw [scanApp_arg argKey ha hea hva, scanApp_comma hcomma, scanApp_fn fnKey hf hef hvf,
      scanApp_close hclose]
  have happStep : p + 7 < p + 8 := by
    have hp := usize_plus_one_gt (inBounds_of_byte happ (by decide))
    simpa only [USize.add_assoc, usize_literal_add 7 1, Nat.reduceAdd] using hp
  have hAppAdvances : p + 7 < f + 1 :=
    USize.lt_trans happStep <| USize.lt_trans argKey.advances <|
      USize.lt_trans ha <| USize.lt_trans (usize_plus_one_gt (inBounds_of_byte hcomma (by decide))) <|
      USize.lt_trans fnKey.advances <|
      USize.lt_trans hf (usize_plus_one_gt (inBounds_of_byte hclose (by decide)))
  have hline : scanLineLoop b (p + 1) true 0 0 .absent =
      .ok (.expr id (.app fn arg)) (e + 1) := by
    rw [scanLine_app appKey hAppAdvances happScan, scanLine_comma hcomma',
      USize.add_assoc f 1 1, usize_literal_add 1 1, scanLine_ie idKey hi hei hvi, scanLine_close he]
  have hp := inBounds_of_byte hopen (by decide)
  simpa +decide [scanLineFwd, notWs_of_nonzero hopen (by decide), hopen, hline,
    notWs_of_nonzero hn (by decide), hn] using hp

/-- A recognized canonical row carries the corresponding result from the general scanner.
Rows outside this byte layout or with more than ten digits in a field use that scanner. -/
inductive CanonicalApp (b : ByteArray) (start : USize) where
  | fallback
  | found (id fn arg : Nat) (next : USize)
      (sound : scanLineFwd b start = .ok (.expr id (.app fn arg)) next)

@[inline] def scanCanonicalApp (b : @& ByteArray) (p : USize) : CanonicalApp b p := Id.run do
  if rs : room b p 14 = true then
    if hs : appStart b p rs = true then
      let arg := scanNumber b (p + 14)
      if ha0 : arg.packed % 16 ≠ 0 then
        let a := p + 14 + (arg.packed % 16).toUSize
        have ⟨ha, hea, hva⟩ := arg.sound ha0
        if rn : room b a 6 = true then
          if hn : appFn b a rn = true then
            let fn := scanNumber b (a + 6)
            if hf0 : fn.packed % 16 ≠ 0 then
              let f := a + 6 + (fn.packed % 16).toUSize
              have ⟨hf, hef, hvf⟩ := fn.sound hf0
              if rd : room b f 7 = true then
                if hd : appId b f rd = true then
                  let id := scanNumber b (f + 7)
                  if hi0 : id.packed % 16 ≠ 0 then
                    let e := f + 7 + (id.packed % 16).toUSize
                    have ⟨hi, hei, hvi⟩ := id.sound hi0
                    if he : lit2 b e 125 10 = true then
                      return .found (id.packed / 16).toNat (fn.packed / 16).toNat
                        (arg.packed / 16).toNat (e + 1 + 1)
                        (canonicalApp_sound rs hs ha hea hva rn hn hf hef hvf rd hd hi hei hvi he)
  return .fallback

/-- Selecting the canonical result when available yields exactly the general
scanner's result, including the record and its position after the newline. -/
theorem scanCanonicalApp_eq (b : ByteArray) (p : USize) :
    (match scanCanonicalApp b p with
      | .fallback => scanLineFwd b p
      | .found id fn arg next _ => .ok (.expr id (.app fn arg)) next) =
      scanLineFwd b p := by
  cases scanCanonicalApp b p with
  | fallback => rfl
  | found _ _ _ _ sound => exact sound.symm

end WindowKernel
