import FormLang.Stage2.TermModelAlgebra
import FormLang.Stage2.TermUniverseEnumeration

/-!
# A countable submodel with the exact product law

Application closure alone would not preserve extensionality, the premise
that a family is sorted, or the reverse implication for uniform sections.
We close also under witnesses refuting these universal tests. A sorted
family is itself the section test against a constant universe. A third
selector retains inhabitants, so proposition truth is reflected too.

The construction works for any ambient `Model` with two distinct elements.
It assumes neither continuity of its operations nor a set-size hierarchy.
-/
namespace FormLang.Stage2.TermKernel.Model

universe u
variable {D : Type u} (M : Model D)

private def tower : Nat → D
  | 0 => M.app (M.app M.S M.K) M.K
  | n+1 => M.app M.K (tower n)

private theorem tower_ne (e t : D) (ne : e ≠ t) (n : Nat) : M.tower 0 ≠ M.tower (n+1) := by
  intro h
  have fixed (x : D) : x = M.tower n := by
    have eq := congrArg (fun f => M.app f x) h
    simpa only [tower, M.appS, M.appK] using eq
  exact ne ((fixed e).trans (fixed t).symm)

include M in
/-- The identity is not a constant, and `K` embeds the entire carrier
as constants. Thus a nontrivial model is necessarily infinite. -/
theorem infinite_of_ne {e t : D} (ne : e ≠ t) : ∃ f : Nat → D, Function.Injective f := by
  refine ⟨M.tower, ?_⟩
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ => exact False.elim (M.tower_ne e t ne _ h)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (M.tower_ne e t ne _ h.symm)
    | succ n =>
      apply congrArg Nat.succ
      apply ih
      simpa only [tower, M.appK] using congrArg (fun f => M.app f e) h

noncomputable section

private def test (P : D → Prop) : D := by
  classical
  exact if h : ∃ x, ¬ P x then Classical.choose h else M.K

private theorem test_all {P : D → Prop} (h : P (M.test P)) : ∀ x, P x := by
  intro x
  apply Classical.byContradiction
  intro bad
  have found : ∃ z, ¬ P z := ⟨x,bad⟩
  rw [test, dite_eq_left found] at h
  exact Classical.choose_spec found h

private def op (e t : D) (i : Nat) (a b c : D) : D :=
  match i with
  | 0 => M.K
  | 1 => M.S
  | 2 => M.prodCode
  | 3 => e
  | 4 => t
  | 5 => M.app a b
  | 6 => M.test fun x => M.app a x = M.app b x
  | 7 => M.test fun x => M.mem x a → M.mem (M.app c x) (M.app b x)
  | 8 => M.test fun x => ¬ M.mem x a
  | j+9 => M.univ j

/-- The enumeration is injective, and its range is closed under the
concrete operations and three counterexample selectors above. -/
structure Hull (e t : D) where
  d : Nat → D
  injective : Function.Injective d
  closed : ∀ i a b c, ∃ n, d n = M.op e t i (d a) (d b) (d c)

theorem exists_hull {e t : D} (ne : e ≠ t) : Nonempty (M.Hull e t) := by
  obtain ⟨s, hs⟩ := M.infinite_of_ne ne
  obtain ⟨d, inj, _, closed⟩ := CountableHull.closed s hs (M.op e t)
  exact ⟨⟨d, inj, closed⟩⟩

namespace Hull
variable {M} {e t : D} (H : M.Hull e t)

private def name (i a b c : Nat) : Nat := Classical.choose (H.closed i a b c)

private theorem named (i a b c : Nat) : H.d (H.name i a b c) = M.op e t i (H.d a) (H.d b) (H.d c) :=
  Classical.choose_spec (H.closed i a b c)

private def ap (f x : Nat) := H.name 5 f x 0
private def sort (j : Nat) := H.name (j+9) 0 0 0

private theorem map_ap (f x : Nat) : H.d (H.ap f x) = M.app (H.d f) (H.d x) := H.named 5 f x 0
private theorem map_sort (j : Nat) : H.d (H.sort j) = M.univ j := H.named (j+9) 0 0 0
private theorem map_K : H.d (H.name 0 0 0 0) = M.K := H.named 0 0 0 0
private theorem map_S : H.d (H.name 1 0 0 0) = M.S := H.named 1 0 0 0
private theorem map_prod : H.d (H.name 2 0 0 0) = M.prodCode := H.named 2 0 0 0

private theorem separate {f g} (h : ∀ n, H.ap f n = H.ap g n) : f = g := by
  apply H.injective
  apply M.extensional
  refine M.test_all (P := fun x => M.app (H.d f) x = M.app (H.d g) x) ?_
  have hit := congrArg H.d (h (H.name 6 f g 0))
  rw [H.map_ap, H.map_ap, H.named] at hit
  exact hit

private theorem sections (a b f : Nat) :
    (∀ n, M.mem (H.d n) (H.d a) → M.mem (H.d (H.ap f n)) (H.d (H.ap b n))) ↔
    (∀ x, M.mem x (H.d a) → M.mem (M.app (H.d f) x) (M.app (H.d b) x)) := by
  constructor
  · intro h
    refine M.test_all (P := fun x => M.mem x (H.d a) →
      M.mem (M.app (H.d f) x) (M.app (H.d b) x)) ?_
    have hit := h (H.name 7 a b f)
    rw [H.map_ap, H.map_ap, H.named] at hit
    exact hit
  · intro h n
    rw [H.map_ap, H.map_ap]
    exact h _

private theorem families {a b j}
    (h : ∀ n, M.mem (H.d n) (H.d a) → M.mem (H.d (H.ap b n)) (H.d (H.sort j))) :
    ∀ x, M.mem x (H.d a) → M.mem (M.app (H.d b) x) (M.univ j) := by
  have all := H.sections a (H.ap (H.name 0 0 0 0) (H.sort j)) b
  simp only [H.map_ap, H.map_K, H.map_sort, M.appK] at all h
  exact all.mp h

/-- Both dependent-product implications use the original index `f`.
No replacement section or independently chosen family of outputs occurs. -/
def model : Model Nat where
  app := H.ap
  K := H.name 0 0 0 0
  S := H.name 1 0 0 0
  appK := by
    intro x y
    apply H.injective
    rw [H.map_ap, H.map_ap, H.map_K, M.appK]
  appS := by
    intro f g x
    apply H.injective
    simp only [H.map_ap, H.map_S, M.appS]
  extensional := H.separate
  mem x a := M.mem (H.d x) (H.d a)
  univ := H.sort
  prodCode := H.name 2 0 0 0
  successor := by
    intro i
    rw [H.map_sort, H.map_sort]
    exact M.successor i
  product := by
    intro a b i j dom fam
    rw [H.map_sort] at dom
    obtain ⟨level, test⟩ := M.product dom (H.families fam)
    rw [H.map_ap, H.map_ap, H.map_prod, H.map_sort]
    exact ⟨level, fun f => (test _).trans (H.sections a b f).symm⟩

theorem K : H.d H.model.K = M.K := H.map_K
theorem S : H.d H.model.S = M.S := H.map_S
theorem prodCode : H.d H.model.prodCode = M.prodCode := H.map_prod
theorem app (f x : Nat) : H.d (H.model.app f x) = M.app (H.d f) (H.d x) := H.map_ap f x
theorem univ (i : Nat) : H.d (H.model.univ i) = M.univ i := H.map_sort i
theorem mem (x a : Nat) : H.model.mem x a ↔ M.mem (H.d x) (H.d a) := Iff.rfl

theorem holds (a : Nat) : H.model.Holds a ↔ M.Holds (H.d a) := by
  unfold Holds
  simp only [H.mem, H.univ]
  constructor
  · rintro ⟨h, n, hn⟩
    exact ⟨h, _, hn⟩
  · rintro ⟨h, x, hx⟩
    refine ⟨h, H.name 8 a 0 0, ?_⟩
    apply Classical.byContradiction
    intro no
    rw [H.named] at no
    exact M.test_all (P := fun y => ¬ M.mem y (H.d a)) no x hx

theorem nontrivial (he : M.mem e (M.univ 0)) (ht : M.mem t (M.univ 0))
    (bot : ∀ x, ¬ M.mem x e) (top : ∀ x, M.mem x t) :
    ∃ p q, H.model.mem p (H.model.univ 0) ∧ H.model.mem q (H.model.univ 0) ∧
      (∀ x, ¬ H.model.mem x p) ∧ ∀ x, H.model.mem x q := by
  have ep : H.d (H.name 3 0 0 0) = e := H.named 3 0 0 0
  have et : H.d (H.name 4 0 0 0) = t := H.named 4 0 0 0
  refine ⟨H.name 3 0 0 0, H.name 4 0 0 0, ?_⟩
  simp only [H.mem, H.univ, ep, et]
  exact ⟨he, ht, fun x => bot _, fun x => top _⟩

end Hull

/-- A reduction in the size of the carrier, not an assumption that a
nontrivial model exists in any universe. -/
theorem exists_nat {e t : D} (he : M.mem e (M.univ 0)) (ht : M.mem t (M.univ 0))
    (bot : ∀ x, ¬ M.mem x e) (top : ∀ x, M.mem x t) :
    ∃ (N : Model Nat) (p q : Nat), N.mem p (N.univ 0) ∧ N.mem q (N.univ 0) ∧
      (∀ x, ¬ N.mem x p) ∧ ∀ x, N.mem x q := by
  have ne : e ≠ t := by
    rintro rfl
    exact bot M.K (top M.K)
  obtain ⟨H⟩ := M.exists_hull ne
  exact ⟨H.model, H.nontrivial he ht bot top⟩

end
end FormLang.Stage2.TermKernel.Model
