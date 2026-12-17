import FormLang.Stage2.TermUniverseMembership

/-!
# Formation by agreement on sorted factors

A ground graph can reserve product-shaped observations before classifying
their arguments as type codes. It suffices to agree with dependent function
space when both the domain and all its actual fibers decode. No inversion
or well-sortedness of arbitrary ground observations is required here.
-/
namespace FormLang.Stage2.TermKernel.SeparatedAlgebra

universe u
variable {D : Type u} {A : SeparatedAlgebra D} {G : Graph D}
  {a b f : D} {i j n : Nat}

def Factors (A : SeparatedAlgebra D) (G : Graph D) : Prop :=
  ∀ {a b Z X} {Y : D → D → Prop}, G (A.prod a b) Z → A.Decode G a X →
    (∀ x, X x → A.Decode G (A.app b x) (Y x)) → Z = A.sections X Y

theorem Inverts.factors (inv : A.Inverts G) (sep : A.Separated G) : A.Factors G := by
  intro a b Z X Y reserved dom family
  obtain ⟨P,hP,fibers⟩ := inv reserved
  cases Decode.unique sep dom hP
  obtain ⟨Q,hQ,rfl⟩ := fibers fun x hx => ⟨_,family x hx⟩
  have same (x) (hx : X x) : Y x = Q x := Decode.ground_inv sep (family x hx) (hQ x hx)
  exact funext fun _ => propext ⟨fun h x hx => (same x hx).symm ▸ h x hx,
    fun h x hx => same x hx ▸ h x hx⟩

namespace Factors
variable (inv : A.Factors G)
include inv

theorem level_pi {P : D → Prop} {Q : D → D → Prop} (dom : A.level G (n+1) a P)
    (family : ∀ x, P x → A.level G (n+1) (A.app b x) (Q x)) :
    A.level G (n+1) (A.prod a b) (A.sections P Q) := by
  by_cases reserved : carrier G (A.prod a b)
  · obtain ⟨Z,hZ⟩ := reserved
    have eq := inv (Y := Q) hZ (decode_level dom) (fun x hx => decode_level (family x hx))
    exact eq ▸ level_ground hZ _
  exact Layer.pi reserved dom family

variable (sep : A.Separated G)
include sep

theorem realize_sections (hi : i ≤ n+1) (hj : j ≤ n+1)
    (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.level G (n+1) (A.prod a b)
      (fun f => ∀ x, A.realizes G x a → A.realizes G (A.app f x) (A.app b x)) :=
  inv.level_pi (Q := fun x r => A.realizes G r (A.app b x))
    (level_raise hi (level_realizes sep dom))
    (fun x hx => level_raise hj (level_realizes sep (family x hx)))

theorem realizes_product (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.realizes G f (A.prod a b) ↔
      ∀ x, A.realizes G x a → A.realizes G (A.app f x) (A.app b x) :=
  realizes_iff sep (decode_level (inv.realize_sections sep
    (Nat.le_succ_of_le (Nat.le_max_left i j)) (Nat.le_succ_of_le (Nat.le_max_right i j)) dom family))

theorem realizes_positive (pos : j ≠ 0) (dom : A.realizes G a (A.univ i))
    (family : ∀ x, A.realizes G x a → A.realizes G (A.app b x) (A.univ j)) :
    A.realizes G (A.prod a b) (A.univ (max i j)) := by
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show max i j ≠ 0 by omega)
  rw [eq,realizes_sort sep]
  exact ⟨_,inv.realize_sections sep (by omega) (by omega) dom family⟩

end Factors
end FormLang.Stage2.TermKernel.SeparatedAlgebra
