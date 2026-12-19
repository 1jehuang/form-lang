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
  bv_decide

theorem read_write (m : RAM) (a v : Word) (w : Width) :
    readLE (writeLE m a v w.bytes) a w.bytes =
      match w with
      | .b => v.toUInt8.toUInt64
      | .half => v.toUInt16.toUInt64
      | .d => v.toUInt32.toUInt64
      | .q => v := by
  cases w <;> simp only [Width.bytes] <;>
    simp (disch := decide) only [step_rw, readLE.eq_1] <;> bv_decide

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
  bv_decide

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
