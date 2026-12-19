import FormLang.Machine.Lower

namespace FormLang.Machine.Proc

private theorem next_offset (a : Word) (i : Nat) :
    a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i+1) := by
  rw [Nat.add_comm i, UInt64.ofNat_add, UInt64.add_assoc]
  rfl

theorem write_away (m : RAM) (a v b : Word) (n : Nat)
    (h : ∀ i < n, a + UInt64.ofNat i ≠ b) : writeLE m a v n b = m b := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [writeLE, ih _ _ _ (fun i hi => by rw [next_offset]; exact h (i+1) (by omega))]
    have ha : a ≠ b := by simpa using h 0 (by omega)
    simp [Ne.symm ha]

theorem read_write_away (m : RAM) (a v b : Word) (n k : Nat)
    (h : ∀ i < n, ∀ j < k, a + UInt64.ofNat i ≠ b + UInt64.ofNat j) :
    readLE (writeLE m a v n) b k = readLE m b k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [readLE, readLE, write_away _ _ _ _ _ (fun i hi => by simpa using h i hi 0 (by omega)),
      ih _ (fun i hi j hj => by rw [next_offset]; exact h i hi (j+1) (by omega))]

private theorem step_rw (m : RAM) (a v : Word) (n : Nat) (hn : n < 8) :
    readLE (writeLE m a v (n+1)) a (n+1) =
      v.toUInt8.toUInt64 ||| (readLE (writeLE (fun i => if i == a then v.toUInt8 else m i)
        (a+1) (v >>> 8) n) (a+1) n <<< 8) := by
  rw [readLE, writeLE, write_away]
  · simp
  intro i hi
  rw [next_offset]
  have h : UInt64.ofNat (i+1) ≠ 0 := by
    intro e
    have := congrArg UInt64.toNat e
    simp [UInt64.toNat_ofNat] at this
    omega
  generalize UInt64.ofNat (i+1) = x at *
  intro e
  apply h
  rw [← UInt64.add_sub_cancel x a, UInt64.add_comm, e, UInt64.sub_self]

private theorem low (x : BitVec 64) (i k : Nat) (hk : k < 64) :
    (x % BitVec.ofNat 64 (2^k)).getLsbD i = (decide (i < k) && x.getLsbD i) := by
  simp [← BitVec.testBit_toNat, BitVec.toNat_umod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hk), Nat.testBit_mod_two_pow]

private theorem readBits (m : RAM) (a v : Word) (n : Nat) (hn : n ≤ 8)
    (i : Nat) (hi : i < 64) :
    (readLE (writeLE m a v n) a n).toBitVec.getLsbD i =
      (decide (i < 8*n) && v.toBitVec.getLsbD i) := by
  induction n generalizing m a v i with
  | zero => simp [readLE]
  | succ n ih =>
    rw [step_rw _ _ _ _ (by omega)]
    have byte (x : BitVec 64) : (x % 256#64).getLsbD i =
        (decide (i < 8) && x.getLsbD i) := low x i 8 (by decide)
    simp [BitVec.getLsbD_shiftLeft, byte]
    by_cases h : i < 8
    · simp [h, show i < 8*(n+1) by omega]
    · rw [ih _ _ _ (by omega) _ (by omega)]
      simp [hi, h, BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega,
        show i - 8 < 8*n ↔ i < 8*(n+1) by omega]

theorem read_write (m : RAM) (a v : Word) (w : Width) :
    readLE (writeLE m a v w.bytes) a w.bytes =
      match w with
      | .b => v.toUInt8.toUInt64
      | .half => v.toUInt16.toUInt64
      | .d => v.toUInt32.toUInt64
      | .q => v := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBits _ _ _ _ (by cases w <;> decide) _ hi]
  cases w <;> simp [Width.bytes]
  · exact (low _ i 8 (by decide)).symm
  · exact (low _ i 16 (by decide)).symm
  · exact (low _ i 32 (by decide)).symm
  · simp [hi]

theorem read_write_q (m : RAM) (a v : Word) : readLE (writeLE m a v 8) a 8 = v :=
  read_write m a v .q

theorem push_pop (f : Frame) (v : Word) :
    readLE (f.push v).mem (f.push v).sp 8 = v ∧ (f.push v).sp + 8 = f.sp := by
  refine ⟨read_write_q f.mem (f.sp - 8) v, ?_⟩
  exact UInt64.sub_add_cancel _ _

theorem Frame.read_write_slot (f : Frame) (i : Nat) (v : Word) :
    (Val.slot i).get (f.write i v) = v := read_write_q f.mem (f.slot i) v

private theorem aligned_sep (p x y u v : Word) (hu : u < 8) (hv : v < 8)
    (h : p - 8*x ≠ p - 8*y) : p - 8*x + u ≠ p - 8*y + v := by
  intro e
  have he := congrArg UInt64.toNat e
  simp [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul] at he
  change UInt64.toNat u < 8 at hu
  change UInt64.toNat v < 8 at hv
  have huv : u = v := UInt64.toNat_inj.mp (by omega)
  subst v
  apply h
  simpa using congrArg (fun t : UInt64 => t - u) e

/-- Distinct indices can alias after 2^61 slots. Compare physical addresses. -/
theorem Frame.slot_disjoint (f : Frame) (i j : Nat) (h : f.slot i ≠ f.slot j) :
    ∀ u < 8, ∀ v < 8, f.slot i + UInt64.ofNat u ≠ f.slot j + UInt64.ofNat v := by
  intro u hu v hv
  apply aligned_sep _ _ _ _ _ _ _ h <;>
    rw [UInt64.lt_iff_toNat_lt] <;> simp [UInt64.toNat_ofNat] <;> omega

theorem Frame.read_write_slot_away (f : Frame) (i j : Nat) (v : Word)
    (h : f.slot i ≠ f.slot j) : (Val.slot j).get (f.write i v) = (Val.slot j).get f :=
  read_write_away f.mem (f.slot i) v (f.slot j) 8 8 (f.slot_disjoint i j h)

end FormLang.Machine.Proc
