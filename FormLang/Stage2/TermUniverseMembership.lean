import FormLang.Stage2.TermUniverseCodes

/-!
# Membership in the stratified code graph

For every separated base with one-step product inversion, the actual
membership relation has the successor law and the exact product extension
law, including for zero targets. Positive targets also have the desired
formation level. The remaining issue for an impredicative interpretation is
*formation* at level zero. This file does not assume it.
-/
namespace FormLang.Stage2.TermKernel.SeparatedAlgebra

universe u
variable {D : Type u} (A : SeparatedAlgebra D) (G : Graph D)

/-- The quantified predicate is unique on every decoded type. -/
def realizes (f a : D) : Prop := ∃ X, A.Decode G a X ∧ X f

variable {A G} {a b f : D} {X : D → Prop} {i j n : Nat}

theorem successor (A : SeparatedAlgebra D) (G : Graph D) (i : Nat) :
    A.realizes G (A.univ i) (A.univ (i+1)) :=
  ⟨_, .sort _, _, level_sort A G i⟩

variable (sep : A.Separated G)
include sep

theorem realizes_iff (h : A.Decode G a X) : A.realizes G f a ↔ X f := by
  constructor
  · rintro ⟨Y, k, ok⟩
    exact Decode.unique sep k h ▸ ok
  · exact fun ok => ⟨_, h, ok⟩

theorem realizes_sort : A.realizes G a (A.univ i) ↔ carrier (A.level G i) a :=
  realizes_iff sep (.sort i)

theorem realizes_ground : A.realizes G a (A.univ 0) ↔ carrier G a := realizes_sort sep

theorem level_realizes (h : A.realizes G a (A.univ i)) :
    A.level G i a (fun f => A.realizes G f a) := by
  obtain ⟨X, hx⟩ := (realizes_sort sep).mp h
  have eq : (fun f => A.realizes G f a) = X :=
    funext fun _ => propext (realizes_iff sep (decode_level hx))
  exact eq.symm ▸ hx

private theorem level_lt (h : A.level G i a X) (eq : a = A.univ j) : j < i := by
  induction i generalizing a X with
  | zero => exact False.elim (sep.noSort (eq ▸ h))
  | succ i ih =>
    change A.Layer G i (A.level G i) a X at h
    cases h with
    | prior h => exact Nat.lt_succ_of_lt (ih h eq)
    | sort => cases A.univ_inj eq; exact Nat.lt_succ_self _
    | pi _ _ _ => exact False.elim (A.prod_ne_univ _ _ _ eq)

/-- Strict stratification, not just the successor half of the model law. -/
theorem realizes_sort_sort : A.realizes G (A.univ j) (A.univ i) ↔ j < i := by
  rw [realizes_sort sep]
  exact ⟨fun ⟨_, h⟩ => level_lt sep h rfl,
    fun lt => ⟨_, level_raise lt (level_sort A G j)⟩⟩

variable (inv : A.Inverts G)
include inv

theorem realize_sections (hi : i ≤ n+1) (hj : j ≤ n+1)
    (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.level G (n+1) (A.prod a b)
      (fun f => ∀ x, A.realizes G x a → A.realizes G (A.app f x) (A.app b x)) :=
  level_pi sep inv (Q := fun x r => A.realizes G r (A.app b x))
    (level_raise hi (level_realizes sep dom))
    (fun x hx => level_raise hj (level_realizes sep (family x hx)))

/-- Exact membership for a single uniform realizer, even when `j = 0`. -/
theorem realizes_product (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.realizes G f (A.prod a b) ↔
      ∀ x, A.realizes G x a → A.realizes G (A.app f x) (A.app b x) :=
  realizes_iff sep (decode_level (realize_sections sep inv
    (Nat.le_succ_of_le (Nat.le_max_left i j)) (Nat.le_succ_of_le (Nat.le_max_right i j))
    dom family))

/-- Positive formation uses the ordinary maximum with no size restriction on
extensions or syntactic restriction on the two input realizers. -/
theorem realizes_positive (pos : j ≠ 0) (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.realizes G (A.prod a b) (A.univ (max i j)) := by
  obtain ⟨n, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show max i j ≠ 0 by omega)
  rw [eq, realizes_sort sep]
  exact ⟨_, realize_sections sep inv (by omega) (by omega) dom family⟩

end FormLang.Stage2.TermKernel.SeparatedAlgebra
