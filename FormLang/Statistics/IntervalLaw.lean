import Init.Data.Rat.Lemmas

/-! Continuous CDFs on rational cuts of the unit interval. The Lipschitz
bound supplies a uniform modulus on these cuts only. This is neither a
construction of the full reals nor a Borel measure. -/
namespace FormLang.Statistics

structure UnitCut where
  val : Rat
  lower : 0 ≤ val
  upper : val ≤ 1

def UnitCut.left : UnitCut := ⟨0, Rat.le_refl, by decide⟩
def UnitCut.right : UnitCut := ⟨1, by decide, Rat.le_refl⟩

structure IntervalLaw where
  cdf : UnitCut → Rat
  atLeft : cdf .left = 0
  atRight : cdf .right = 1
  monotone : ∀ {x y : UnitCut}, x.val ≤ y.val → cdf x ≤ cdf y
  slope : Rat
  slope_nonneg : 0 ≤ slope
  lipschitz : ∀ {x y : UnitCut}, x.val ≤ y.val → cdf y - cdf x ≤ slope * (y.val - x.val)

namespace IntervalLaw

variable (d : IntervalLaw) {x y z : UnitCut}

/-- Probability of (x,y]. The order witness excludes signed differences. -/
def prob (x y : UnitCut) (_ : x.val ≤ y.val) : Rat := d.cdf y - d.cdf x

theorem nonneg (h : x.val ≤ y.val) : 0 ≤ d.prob x y h :=
  (Rat.le_iff_sub_nonneg _ _).mp (d.monotone h)

theorem le_one (h : x.val ≤ y.val) : d.prob x y h ≤ 1 := by
  have hx : 0 ≤ d.cdf x := d.atLeft ▸ d.monotone (x := .left) x.lower
  have hy : d.cdf y ≤ 1 := d.atRight ▸ d.monotone (y := .right) y.upper
  apply Rat.sub_right_le_iff_le_add.mpr
  exact Rat.le_trans hy (by simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := 1)).mpr hx)

theorem normalized : d.prob .left .right UnitCut.left.upper = 1 := by
  unfold prob
  rw [d.atLeft, d.atRight, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem partition (h : x.val ≤ y.val) (k : y.val ≤ z.val) :
    d.prob x y h + d.prob y z k = d.prob x z (Rat.le_trans h k) := by
  unfold prob
  rw [Rat.add_comm, Rat.sub_eq_add_neg (d.cdf y), ← Rat.add_assoc,
    Rat.sub_add_cancel, Rat.sub_eq_add_neg]

def uniform : IntervalLaw where
  cdf := UnitCut.val
  atLeft := rfl
  atRight := rfl
  monotone h := h
  slope := 1
  slope_nonneg := by decide
  lipschitz := by intro x y _; rw [Rat.one_mul]; exact Rat.le_refl

theorem uniform_prob (h : x.val ≤ y.val) : uniform.prob x y h = y.val - x.val := rfl

end IntervalLaw
end FormLang.Statistics
