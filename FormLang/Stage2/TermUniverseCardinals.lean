import FormLang.Stage2.TermUniverseSizes

/-!
# The cardinal content of the set-size hypothesis

Each cut is a class of cardinals (types up to injection) containing one
and closed under powers and dependent sums. It has an upper bound that
lies in the next cut. This is stated using just functions and `Type`,
without assuming an ordinal library or a particular encoding of sets.

The diagonal argument below makes the bound strict. Extracting these
cuts from `Sizes` proves a necessary condition for *this full-set coding*,
not a lower bound for arbitrary interpretations of the term kernel.
-/
namespace FormLang.Stage2.TermKernel

universe u

structure CardinalCuts where
  cap : Nat → Type u
  small : Nat → Type u → Prop
  infinite : ∃ f : Nat → cap 0, Function.Injective f
  one : small 0 PUnit
  down : ∀ {i A B} (f : A → B), Function.Injective f → small i B → small i A
  upper : ∀ {i A}, small i A → ∃ f : A → cap i, Function.Injective f
  next : ∀ i, small (i+1) (cap i)
  sum : ∀ {i A} {B : A → Type u}, small i A → (∀ x, small i (B x)) → small i (Sigma B)
  power : ∀ {i A}, small i A → small i (A → Prop)

namespace CardinalCuts

variable (C : CardinalCuts.{u}) {i j : Nat} {A B : Type u}

theorem raise (h : C.small i A) (le : i ≤ j) : C.small j A := by
  induction le with
  | refl => exact h
  | @step n _ ih =>
    obtain ⟨f, hf⟩ := C.upper ih
    exact C.down f hf (C.next n)

theorem natural (i : Nat) : C.small (i+1) (ULift.{u} Nat) := by
  obtain ⟨f, hf⟩ := C.infinite
  exact C.raise (C.down (fun n : ULift Nat => f n.down)
    (fun _ _ e => congrArg ULift.up (hf e)) (C.next 0)) (Nat.succ_le_succ (Nat.zero_le i))

theorem prod (h : C.small i A) (k : C.small i B) : C.small i (A × B) := by
  apply C.down (fun p : A × B => (⟨p.1, p.2⟩ : Σ _ : A, B)) _ (C.sum h (fun _ => k))
  rintro ⟨x,y⟩ ⟨a,b⟩ e
  cases e
  rfl

theorem image (h : C.small i A) (f : A → B) (P : B → Prop)
    (surj : ∀ b, P b → ∃ a, f a = b) : C.small i (Subtype P) := by
  have hit (x : Subtype P) := surj x.1 x.2
  apply C.down (fun x => Classical.choose (hit x)) _ h
  intro x y e
  exact Subtype.ext ((Classical.choose_spec (hit x)).symm.trans
    ((congrArg f e).trans (Classical.choose_spec (hit y))))

/-- Cantor diagonalization, using the injection rather than a chosen
partial inverse. No cut can contain its own bound. -/
theorem strict (i : Nat) : ¬ C.small i (C.cap i) := by
  intro h
  obtain ⟨f, hf⟩ := C.upper (C.power h)
  let D : C.cap i → Prop := fun x => ∃ P, f P = x ∧ ¬ P x
  have deny : ¬ D (f D) := by
    rintro ⟨P, eq, no⟩
    cases hf eq
    exact no ⟨_, rfl, no⟩
  exact deny ⟨_, rfl, deny⟩

theorem grows (le : i < j) : ¬ ∃ f : C.cap j → C.cap i, Function.Injective f := by
  rintro ⟨f, hf⟩
  exact C.strict j (C.down f hf (C.raise (C.next i) le))

end CardinalCuts

namespace Sizes

variable {V : Type u} (H : Sizes V) {A B : Type u} {i : Nat}

/-- A cardinal is admitted when it fits into *some* small set, even if
its particular presentation does not itself consist of low labels. -/
def admits (i : Nat) (A : Type u) :=
  ∃ X, H.small i X ∧ ∃ f : A → Subtype X, Function.Injective f

theorem admits_down (f : A → B) (hf : Function.Injective f) (h : H.admits i B) :
    H.admits i A := by
  obtain ⟨X, small, g, hg⟩ := h
  exact ⟨X, small, g ∘ f, fun _ _ e => hf (hg e)⟩

theorem admits_upper (h : H.admits i A) :
    ∃ f : A → Subtype (H.low i), Function.Injective f := by
  obtain ⟨X, small, f, hf⟩ := h
  exact ⟨fun x => ⟨(f x).1, H.small_low small (f x).2⟩,
    fun _ _ e => hf (Subtype.ext (congrArg (fun x : Subtype (H.low i) => x.val) e))⟩

theorem admits_power (h : H.admits i A) : H.admits i (A → Prop) := by
  obtain ⟨X, small, f, hf⟩ := h
  let Y (P : A → Prop) (x : V) := ∃ a, P a ∧ (f a).1 = x
  have sub (P) : ∀ x, Y P x → X x := by
    rintro _ ⟨a, _, rfl⟩
    exact (f a).2
  have hit (P : A → Prop) (a) : Y P (f a).1 ↔ P a := by
    constructor
    · rintro ⟨b, hb, e⟩
      exact hf (Subtype.ext e) ▸ hb
    · exact fun ha => ⟨a, ha, rfl⟩
  refine ⟨_, H.small_power small, fun P => ⟨H.pack (Y P), _, sub P, rfl⟩, ?_⟩
  intro P Q e
  have eq := H.pack_inj (H.small_sub small (sub P)) (H.small_sub small (sub Q))
    (congrArg Subtype.val e)
  funext a
  rw [← propext (hit P a), eq, propext (hit Q a)]

theorem admits_sum {B : A → Type u} (h : H.admits i A) (k : ∀ a, H.admits i (B a)) :
    H.admits i (Sigma B) := by
  obtain ⟨X, small, f, hf⟩ := h
  let Y (a) := Classical.choose (k a)
  have spec (a) : H.small i (Y a) ∧ ∃ g : B a → Subtype (Y a), Function.Injective g :=
    Classical.choose_spec (k a)
  let g (a) := Classical.choose (spec a).2
  let Z (x y : V) := ∃ a, (f a).1 = x ∧ Y a y
  have fit (x : V) (_ : X x) : H.small i (Z x) := by
    by_cases ok : ∃ a, (f a).1 = x
    · obtain ⟨a, rfl⟩ := ok
      apply H.small_sub (spec a).1
      rintro _ ⟨b, e, hy⟩
      exact hf (Subtype.ext e) ▸ hy
    · exact H.small_sub small (fun _ ⟨a,e,_⟩ => False.elim (ok ⟨a,e⟩))
  refine ⟨_, H.small_sum small fit, fun ⟨a,b⟩ =>
    ⟨_, _, _, (f a).2, ⟨a, rfl, (g a b).2⟩, rfl⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  obtain ⟨left, right⟩ := H.pair_inj (congrArg Subtype.val e)
  cases hf (Subtype.ext left)
  have eq : b = d := Classical.choose_spec (spec a).2 (Subtype.ext right)
  cases eq
  rfl

/-- This implication does not need any particular indexing or path
coding of small sets. It holds for every possible `Sizes` witness. -/
def cuts : CardinalCuts.{u} where
  cap i := Subtype (H.low i)
  small := H.admits
  infinite := ⟨fun n => ⟨H.tag n, H.low_tag 0 n⟩, fun _ _ e => H.tag_inj (congrArg Subtype.val e)⟩
  one := ⟨_, H.small_single (H.low_tag 0 0), fun _ => ⟨_, rfl⟩, fun _ _ _ => rfl⟩
  down := H.admits_down
  upper := H.admits_upper
  next i := ⟨_, H.small_levels i, id, fun _ _ e => e⟩
  sum := H.admits_sum
  power := H.admits_power

end Sizes
end FormLang.Stage2.TermKernel
