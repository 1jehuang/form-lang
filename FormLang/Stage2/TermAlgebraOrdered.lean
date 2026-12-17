import FormLang.Stage2.TermAlgebraOrder
import FormLang.Stage2.TermUniverseOrder

/-! Truth markers (colors 0 and 1), product observations (2) and all
universes (3 and up) use disjoint colors. Unions preserve each of their
observations. This proves the order laws, not an interpretation of the
object logic or a procedure for deciding semantic truth. -/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered

variable {i j : Nat} {a b c d : D} {v w : Bool}

theorem tag_le (h : tag i ≤ tag j) : i = j := h (t := .atom i) rfl

theorem tag_pair (h : tag i ≤ pair a b) : i = 2 := pair_color (h (t := .atom i) rfl)

theorem pair_tag (h : pair a b ≤ tag i) : 2 = i := by
  obtain ⟨t,hit⟩ := pair_hit a b
  exact (pair_color hit).symm.trans (h hit)

theorem pair_ne (a b : D) (i : Nat) (off : 2 ≠ i) : pair a b ≠ tag i :=
  fun h => off (pair_tag (a := a) (b := b) (i := i) (h ▸ le_refl _))

def base : SeparatedAlgebra D where
  app := app
  K := K
  S := S
  appK := appK
  appS := appS
  extensional := extensional
  univ i := tag (i+3)
  bot := tag 0
  top := tag 1
  prodCode := pairing
  univ_inj h := by have := tag_inj h; omega
  prod_inj := by
    intro a b c d eq
    change pair a b = pair c d at eq
    have inc : pair a b ≤ pair c d := eq ▸ le_refl _
    have dec : pair c d ≤ pair a b := eq ▸ le_refl _
    exact ⟨le_antisymm (pair_le inc).1 (pair_le dec).1,
      le_antisymm (pair_le inc).2 (pair_le dec).2⟩
  bot_ne_top h := Nat.zero_ne_one (tag_inj h)
  univ_ne_bot _ h := Nat.succ_ne_zero _ (tag_inj h)
  univ_ne_top _ h := Nat.succ_ne_zero _ (Nat.succ.inj (tag_inj h))
  prod_ne_bot a b := pair_ne a b _ (by decide)
  prod_ne_top a b := pair_ne a b _ (by decide)
  prod_ne_univ a b i := pair_ne a b _ (by omega)

theorem bit_eq (v : Bool) : base.bit v = tag v.toNat := by cases v <;> rfl

theorem bit_eq_of_tag (h : v.toNat = w.toNat) : v = w := by cases v <;> cases w <;> first | rfl | cases h

theorem bit_low (v : Bool) : v.toNat < 2 := by cases v <;> decide

def bridge (a b : D) (v : Bool) : D where
  has t := (pair a b).has t ∨ t.color = v.toNat
  closed h e := e.imp (fun r => (pair a b).closed h r) (fun r => h.color_eq.symm.trans r)

theorem into_bridge (h : tag i ≤ bridge a b v) : i = 2 ∨ i = v.toNat :=
  (h (t := .atom i) rfl).imp_left pair_color

theorem project_bridge (h : pair a b ≤ bridge c d v) : pair a b ≤ pair c d := by
  intro t hit
  rcases h hit with yes|eq
  · exact yes
  have := bit_low v
  have := pair_color hit
  omega

def instanceD : OrderedAlgebra D where
  toSeparatedAlgebra := base
  refl := le_refl
  trans := le_trans
  app_mono := fun h k => le_trans (mono_left h _) (mono_right _ k)
  prod_le := pair_le
  univ_le h := by have := tag_le h; omega
  bit_le := by
    intro v w h
    rw [bit_eq,bit_eq] at h
    exact bit_eq_of_tag (tag_le h)
  prod_not_le_univ _ _ _ h := by have := pair_tag h; omega
  univ_not_le_prod _ _ _ h := by have := tag_pair h; omega
  bit_not_le_univ v i h := by rw [bit_eq] at h; have := tag_le h; have := bit_low v; omega
  univ_not_le_bit i v h := by rw [bit_eq] at h; have := tag_le h; have := bit_low v; omega
  prod_not_le_bit a b v h := by rw [bit_eq] at h; have := pair_tag h; have := bit_low v; omega
  bit_not_le_prod v a b h := by rw [bit_eq] at h; have := tag_pair h; have := bit_low v; omega
  bridge := bridge
  prod_le_bridge _ _ _ := fun hit => .inl hit
  bit_le_bridge _ _ _ := by rw [bit_eq]; exact fun hit => .inr hit
  bridge_prod := project_bridge
  bridge_bit := by
    intro v a b w h
    rw [bit_eq] at h
    exact bit_eq_of_tag ((into_bridge h).resolve_left (Nat.ne_of_lt (bit_low v)))
  univ_not_le_bridge i a b v h := by have := into_bridge h; have := bit_low v; omega

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered
