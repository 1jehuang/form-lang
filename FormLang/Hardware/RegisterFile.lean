import Std

/-! Architectural register effects in 64-bit mode. Reference: Intel 64 and
IA-32 SDM, Vol. 1 §3.4.1.1 and Vol. 2 `PADDQ/VPADDQ`. Preconditions: legal,
already decoded register operands, enabled ISA/OS state, normal completion.
Only 16 GPRs and the low 256 bits of 16 vector registers are projected.
No EVEX/ZMM, masks, APX, memory operands, flags, decoding, faults, timing,
physical register renaming, or dependency/latency claims. -/
namespace FormLang.Hardware.RegisterFile

abbrev Reg := Fin 16
abbrev Word := BitVec 64
abbrev GPR := Reg → Word

/-- One canonical backing register per architectural number. -/
def put {α : Type} (s : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun i => if i = r then v else s i

@[simp] theorem put_same {α} (s : Reg → α) (r : Reg) (v : α) : put s r v r = v := by simp [put]
@[simp] theorem put_other {α} (s : Reg → α) (r i : Reg) (v : α) (h : i ≠ r) :
    put s r v i = s i := by simp [put, h]

def write64 (s : GPR) (r : Reg) (v : Word) := put s r v
def write32 (s : GPR) (r : Reg) (v : BitVec 32) := put s r (v.zeroExtend 64)
def write16 (s : GPR) (r : Reg) (v : BitVec 16) := put s r ((s r).extractLsb' 16 48 ++ v)
def write8 (s : GPR) (r : Reg) (v : BitVec 8) := put s r ((s r).extractLsb' 8 56 ++ v)
/-- AH/CH/DH/BH only. The caller has established absence of a REX prefix. -/
abbrev highParent (r : Fin 4) : Reg := r.castLE (by decide)
def writeHigh8 (s : GPR) (r : Fin 4) (v : BitVec 8) :=
  let i : Reg := highParent r
  put s i ((s i).extractLsb' 16 48 ++ v ++ (s i).extractLsb' 0 8)

theorem write64_value (s : GPR) (r : Reg) (v : Word) : write64 s r v r = v := put_same ..
theorem write32_parts (s : GPR) (r : Reg) (v : BitVec 32) :
    (write32 s r v r).extractLsb' 0 32 = v ∧ (write32 s r v r).extractLsb' 32 32 = 0 := by
  simp only [write32, put_same]; bv_decide
theorem write16_parts (s : GPR) (r : Reg) (v : BitVec 16) :
    (write16 s r v r).extractLsb' 0 16 = v ∧
    (write16 s r v r).extractLsb' 16 48 = (s r).extractLsb' 16 48 := by
  simp only [write16, put_same]; bv_decide
theorem write8_parts (s : GPR) (r : Reg) (v : BitVec 8) :
    (write8 s r v r).extractLsb' 0 8 = v ∧
    (write8 s r v r).extractLsb' 8 56 = (s r).extractLsb' 8 56 := by
  simp only [write8, put_same]; bv_decide
theorem writeHigh8_parts (s : GPR) (r : Fin 4) (v : BitVec 8) :
    let i : Reg := highParent r
    let w := writeHigh8 s r v i
    w.extractLsb' 8 8 = v ∧ w.extractLsb' 0 8 = (s i).extractLsb' 0 8 ∧
    w.extractLsb' 16 48 = (s i).extractLsb' 16 48 := by
  dsimp only; simp only [writeHigh8, put_same]; bv_decide

/-- YMM lane zero is least significant. XMM is a view, not separate state. -/
abbrev Ymm := Fin 4 → Word
abbrev Xmm := Fin 2 → Word
abbrev Vectors := Reg → Ymm
def xmm (s : Vectors) (r : Reg) : Xmm := fun i => s r (i.castLE (by decide))

/-- Legacy destructive PADDQ: upper half of destination survives. -/
def paddq (s : Vectors) (d b : Reg) := put s d fun i =>
  if i.val < 2 then s d i + s b i else s d i
/-- Non-destructive VEX encoding: both inputs read from the pre-state. -/
def vpaddq128 (s : Vectors) (d a b : Reg) := put s d fun i =>
  if i.val < 2 then s a i + s b i else 0
def vpaddq256 (s : Vectors) (d a b : Reg) := put s d fun i => s a i + s b i

theorem paddq_low (s : Vectors) (d b : Reg) (i : Fin 2) :
    xmm (paddq s d b) d i = xmm s d i + xmm s b i := by simp [xmm, paddq, i.isLt]
theorem vpaddq128_low (s : Vectors) (d a b : Reg) (i : Fin 2) :
    xmm (vpaddq128 s d a b) d i = xmm s a i + xmm s b i := by simp [xmm, vpaddq128, i.isLt]
theorem upper_difference (s : Vectors) (d a b : Reg) (i : Fin 4) (h : 2 ≤ i.val) :
    paddq s d b d i = s d i ∧ vpaddq128 s d a b d i = 0 := by
  simp [paddq, vpaddq128, Nat.not_lt.mpr h]
theorem vpaddq256_lanes (s : Vectors) (d a b : Reg) (i : Fin 4) :
    vpaddq256 s d a b d i = s a i + s b i := by simp [vpaddq256]

end FormLang.Hardware.RegisterFile
