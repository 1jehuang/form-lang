import FormLang.Backend.Rv64Proof

/-! Ordinary RV64 lowering emits only words that fit in four bytes. The raw
encoders take unbounded register numbers, so we first recover register bounds
from successful lowering. Immediate fields are already masked by the encoders. -/
namespace FormLang.Stage2.NativeWordBounds
open Isa Backend.Rv64

private def Registers : RInstr → Prop
  | .addi d s _ | .addiw d s _ | .slli d s _ | .ld d s | .sd d s | .beq d s _ =>
      d < 32 ∧ s < 32
  | .lui d _ => d < 32
  | .add d a b | .sub d a b | .sltu d a b | .and d a b => d < 32 ∧ a < 32 ∧ b < 32
  | .sfence | .j _ | .ecall => True

private theorem masked {x m n : Nat} (h : m <<< n < 2^32) : (x &&& m) <<< n < 2^32 := by
  simp only [Nat.shiftLeft_eq] at *
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ Nat.and_le_right) h

private theorem immediate (x : Int) (n : Nat) : bits x n < 2^n := by
  exact (Int.toNat_lt' (Nat.pow_pos (by decide))).2
    (Int.emod_lt_of_pos x (Int.pow_pos (by decide : (0 : Int) < 2)))

private theorem shifted {x n m : Nat} (hx : x < m) (h : m <<< n ≤ 2^32) :
    x <<< n < 2^32 := by
  simp only [Nat.shiftLeft_eq] at *
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos (by decide))) h

-- Combine bounds in the same left-to-right order as the encoder fields.
local infixl:55 " ⊔₃₂ " => Nat.or_lt_two_pow

private theorem r_bound {a b d f g : Nat} (ha : a < 32) (hb : b < 32) (hd : d < 32)
    (hf : f < 128) (hg : g < 8) : rType f b a g d 0x33 < 2^32 := by
  unfold rType
  exact shifted hf (by decide) ⊔₃₂ shifted hb (by decide) ⊔₃₂ shifted ha (by decide) ⊔₃₂
    shifted hg (by decide) ⊔₃₂ shifted hd (by decide) ⊔₃₂ (by decide)

private theorem i_bound {a d g op : Nat} (x : Int) (ha : a < 32) (hd : d < 32)
    (hg : g < 8) (hop : op < 2^32) : iType x a g d op < 2^32 := by
  unfold iType
  exact shifted (immediate x 12) (by decide) ⊔₃₂ shifted ha (by decide) ⊔₃₂
    shifted hg (by decide) ⊔₃₂ shifted hd (by decide) ⊔₃₂ hop

private theorem encode_bound {i : RInstr} (h : Registers i) : i.encode < 2^32 := by
  cases i with
  | addi | addiw | slli | ld => exact i_bound _ h.2 h.1 (by decide) (by decide)
  | add | sub | sltu | and => exact r_bound h.2.1 h.2.2 h.1 (by decide) (by decide)
  | lui d x =>
    exact shifted (immediate x 20) (by decide) ⊔₃₂ shifted (show d < 32 from h) (by decide) ⊔₃₂
      (by decide)
  | sd =>
    exact (by decide) ⊔₃₂ shifted h.1 (by decide) ⊔₃₂ shifted h.2 (by decide) ⊔₃₂
      (by decide) ⊔₃₂ (by decide) ⊔₃₂ (by decide)
  | beq =>
    exact masked (by decide) ⊔₃₂ masked (by decide) ⊔₃₂ shifted h.2 (by decide) ⊔₃₂
      shifted h.1 (by decide) ⊔₃₂ (by decide) ⊔₃₂ masked (by decide) ⊔₃₂ masked (by decide) ⊔₃₂
      (by decide)
  | j =>
    exact masked (by decide) ⊔₃₂ masked (by decide) ⊔₃₂ masked (by decide) ⊔₃₂
      masked (by decide) ⊔₃₂ (by decide) ⊔₃₂ (by decide)
  | sfence | ecall => decide

private theorem li_registers {d : Nat} (hd : d < 32) (fuel : Nat) (x : Int) :
    ∀ i ∈ liS d fuel x, Registers i := by
  induction fuel generalizing x with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp [Registers, hd]
    split
    · dsimp only; split <;> simp [Registers, hd]
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · exact ih _ i h
      · split at h <;> simp at h <;> rcases h with rfl | rfl <;> simp [Registers, hd]

private theorem basic_registers {b : Basic} {xs : List RInstr} (ok : lowerB b = .ok xs) :
    ∀ i ∈ xs, Registers i := by
  cases b with
  | li => obtain ⟨hr, _, rfl⟩ := lowerB_li ok; exact li_registers (by omega) _ _
  | add => obtain ⟨_, _, _, rfl⟩ := lowerB_add ok; simp [Registers]; omega
  | sub => obtain ⟨_, _, _, rfl⟩ := lowerB_sub ok; simp [Registers, TP]; omega
  | ld => obtain ⟨_, _, rfl⟩ := lowerB_ld ok; simp [Registers, TP, GP]; omega
  | st => obtain ⟨_, _, rfl⟩ := lowerB_st ok; simp [Registers, TP, GP]; omega
  | fence => cases ok; simp [Registers]
  | ldw | stw => cases ok

private theorem instr_registers {C : List Instr} {k : Nat} {a : Instr} {xs : List RInstr}
    (ok : lowerI C k a = .ok xs) : ∀ i ∈ xs, Registers i := by
  cases a with
  | basic b => exact basic_registers (b := b) ok
  | bz => obtain ⟨_, _, _, rfl⟩ := lowerI_bz ok; simp [Registers]; omega
  | jmp => obtain ⟨_, _, rfl⟩ := lowerI_jmp ok; simp [Registers]

private theorem from_registers {C code : List Instr} {k : Nat} {xs : List RInstr}
    (ok : lowerFrom C k code = .ok xs) : ∀ i ∈ xs, Registers i := by
  induction code generalizing k xs with
  | nil => cases ok; simp [Registers]
  | cons a rest ih =>
    simp only [lowerFrom, bind, Except.bind] at ok
    split at ok; · cases ok
    rename_i chunk hchunk
    split at ok; · cases ok
    rename_i tail htail
    simp [pure, Except.pure] at ok; subst xs
    intro i hi
    exact (List.mem_append.mp hi).elim (instr_registers hchunk i) (ih htail i)

/-- Every instruction of an accepted abstract image, including ECALL, fits in 32 bits. -/
theorem lowerA_bound {C : List Instr} {xs : List RInstr} (ok : lowerA C = .ok xs) :
    ∀ i ∈ xs, i.encode < 2^32 :=
  fun i hi => encode_bound (from_registers (C := C) (code := C) (k := 0) ok i hi)

/-- The ordinary two-pass emitter preserves the four-byte word bound. -/
theorem words_bound {C : List Instr} {ws : List Nat} (normal : usesZeroTemp C = false)
    (ok : Reloc.words C = .ok ws) : ∀ w ∈ ws, w < 2^32 := by
  rw [Reloc.words_eq] at ok
  simp only [lower, lowerProgram, normal, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ok
  split at ok; · cases ok
  rename_i xs code
  simp [pure, Except.pure] at ok; subst ws
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact lowerA_bound code i hi

end FormLang.Stage2.NativeWordBounds
