import FormLang.Hardware.RegisterFile

/-! Intel SDM 253665-086US. See docs/INTEL-SDM-COVERAGE.md. Observable:
active destination quadword lanes on normal completion, not the whole state. -/
namespace FormLang.Hardware.IntelSDM.PackedAdd
open RegisterFile

/-- Mathematical relation, deliberately not defined by executing the model. -/
def Reference {n : Nat} (a b out : Fin n → Word) : Prop :=
  ∀ i, (out i).toNat = ((a i).toNat + (b i).toNat) % 2^64

private theorem ref_iff {n : Nat} (a b out : Fin n → Word) :
    Reference a b out ↔ out = fun i => a i + b i := by
  constructor
  · intro h; funext i; apply BitVec.eq_of_toNat_eq; exact h i
  · rintro rfl; intro i; rfl

/-- Arbitrary register choices, including aliased operands. No lost or invented
active-lane results in the legacy 128-bit operation. -/
theorem legacy_exact (s : Vectors) (d b : Reg) (out : Xmm) :
    Reference (xmm s d) (xmm s b) out ↔ out = xmm (paddq s d b) d := by
  rw [ref_iff, show xmm (paddq s d b) d = _ from funext (paddq_low s d b)]

theorem avx2_exact (s : Vectors) (d a b : Reg) (out : Ymm) :
    Reference (s a) (s b) out ↔ out = vpaddq256 s d a b d := by
  rw [ref_iff, show vpaddq256 s d a b d = _ from funext (vpaddq256_lanes s d a b)]

end FormLang.Hardware.IntelSDM.PackedAdd
