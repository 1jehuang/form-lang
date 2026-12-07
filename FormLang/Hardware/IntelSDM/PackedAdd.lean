import FormLang.Hardware.X86Leaf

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

theorem avx128_exact (s : Vectors) (d a b : Reg) (out : Xmm) :
    Reference (xmm s a) (xmm s b) out ↔ out = xmm (vpaddq128 s d a b) d := by
  rw [ref_iff, show xmm (vpaddq128 s d a b) d = _ from funext (vpaddq128_low s d a b)]

/-- Observations for the three pinned register encodings: destination arithmetic,
legacy upper-lane preservation, and the complete non-destination frame. -/
def StepSpec (op : PackedDecode.Op) (s t : Vectors) : Prop :=
  (∀ r : Reg, r ≠ 0 → t r = s r) ∧ match op with
  | .addXmm0Xmm1 => Reference (xmm s 0) (xmm s 1) (xmm t 0) ∧
      ∀ i : Fin 4, 2 ≤ i.val → t 0 i = s 0 i
  | .addYmm0Ymm1Ymm2 => Reference (s 1) (s 2) (t 0)

  | .addXmm0Xmm1Xmm2 => Reference (xmm s 1) (xmm s 2) (xmm t 0) ∧
      ∀ i : Fin 4, 2 ≤ i.val → t 0 i = 0

/-- Exact result of fetching the specified complete encoding under normal
completion assumptions. Not a decoder for alternative encodings. -/
theorem bytes_exact (op : PackedDecode.Op) (f : PackedDecode.Features) (s t : Vectors)
    (h : PackedDecode.enabled f op = true) :
    X86Leaf.executePacked f (PackedDecode.bytes op) s = .ok t ↔ StepSpec op s t := by
  have decoded := (PackedDecode.decode_exact (PackedDecode.bytes op) op).2 rfl
  simp only [X86Leaf.executePacked, PackedDecode.admit, decoded, h, ite_true]
  cases op <;> simp only [StepSpec] <;> constructor
  · intro he; cases he
    refine ⟨fun r hr => put_other _ _ _ _ hr, (legacy_exact _ _ _ _).2 rfl, ?_⟩
    intro i hi; exact (upper_difference s 0 0 1 i hi).1
  · rintro ⟨frame, lo, hi⟩
    have eqn := (legacy_exact _ _ _ _).1 lo
    have same : paddq s 0 1 = t := by
      funext r i; by_cases hr : r = 0
      · subst r; by_cases low : i.val < 2
        · exact (congrFun eqn (⟨i.val,low⟩ : Fin 2)).symm
        · exact ((upper_difference s 0 0 1 i (by omega)).1).trans (hi i (by omega)).symm
      · simp [paddq, put, hr, frame r hr]
    rw [same]
  · intro he; cases he
    exact ⟨fun r hr => put_other _ _ _ _ hr, (avx2_exact _ _ _ _ _).2 rfl⟩
  · rintro ⟨frame, lanes⟩
    have same : vpaddq256 s 0 1 2 = t := by
      funext r; by_cases hr : r = 0
      · subst r; exact ((avx2_exact _ _ _ _ _).1 lanes).symm
      · simp [vpaddq256, put, hr, frame r hr]
    rw [same]
  · intro he; cases he
    refine ⟨fun r hr => put_other _ _ _ _ hr, (avx128_exact _ _ _ _ _).2 rfl, ?_⟩
    intro i hi; exact (upper_difference s 0 1 2 i hi).2
  · rintro ⟨frame, lo, hi⟩
    have eqn := (avx128_exact s 0 1 2 (xmm t 0)).1 lo
    have same : vpaddq128 s 0 1 2 = t := by
      funext r i; by_cases hr : r = 0
      · subst r; by_cases low : i.val < 2
        · exact (congrFun eqn (⟨i.val,low⟩ : Fin 2)).symm
        · exact ((upper_difference s 0 1 2 i (by omega)).2).trans (hi i (by omega)).symm
      · simp [vpaddq128, put, hr, frame r hr]
    rw [same]

end FormLang.Hardware.IntelSDM.PackedAdd
