import FormLang.Stage2.TermUniverseLift

/-!
# Reflection of sorted products through the small graph

A sorted product comparable to a small observation has the extension of
that observation. The actual domain or family need not be a small code.
Finite presentations test the translated family at the domain probes,
while quantification over the first positive universe uses independent
names. The result removes the reservation on product-shaped observations
in the positive tower.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent

open SeparatedAlgebra OrderedAlgebra Palette

variable {a b d x : D} {X : D → Prop} {Y : D → D → Prop} {A : Test}

namespace View

private theorem finite {B : A.V → Form} (ok : A.Sound Truth)
    (fam : ∀ x, A.has Truth x → View (app b x) (Y x))
    (obs : ∀ i, Small (app d (A.probe i)) (B i)) (rel : Near b d) :
    large.sections (A.has Truth) Y = denote Truth (formPi A B) := by
  have eq {x i} (hx : A.index Truth x i) : Y x = denote Truth (B i) :=
    (fiber ok fam hx).trans ((fam _ ⟨i, ok.probe i⟩).reflect (obs i) (near_app instanceD rel _))
  funext f
  apply propext
  rw [formPi_iff ok (fun i => (obs i).correct)]
  exact ⟨fun h x i hx => eq hx ▸ h x ⟨i, hx⟩, fun h x ⟨i, hx⟩ => (eq hx).symm ▸ h x i hx⟩

private theorem first {Q : D → Prop} (fam : ∀ x, Codes x → View (app b x) (Y x))
    (obs : ∀ z, Named z → Small (app d z) (scalar (Q z))) (rel : Near b d) :
    large.sections Codes Y = denote Truth (scalar (∀ z, Named z → Q z)) := by
  have eq {z} (hz : Named z) : Y z = denote Truth (scalar (Q z)) :=
    (fam z hz.codes).reflect (obs z hz) (near_app instanceD rel z)
  funext f
  apply propext
  rw [scalar_iff]
  constructor
  · intro h z hz
    exact (scalar_iff (x := app f z) (L := Truth)).mp (eq hz ▸ h z hz.codes)
  · intro h x hx
    obtain ⟨z, hz, e⟩ := named_fiber fam hx
    rw [e, eq hz]
    exact scalar_iff.mpr (h z hz)

/-- Reflection also holds when the two product codes are only comparable,
including when the larger observation is a join of small codes. -/
theorem reflect_pi (dom : View a X) (fam : ∀ x, X x → View (app b x) (Y x)) :
    Reflect (pair a b) (large.sections X Y) := by
  intro y t h rel
  induction h with
  | atom => exact False.elim (bit_not_pair rel.flip)
  | prop => exact False.elim (pair_not_sort (n := 0) rel)
  | void small =>
    cases dom.reflect small (pair_near rel).1
    exact funext fun _ => propext ⟨fun _ => full_iff.mpr trivial, fun _ _ hx => False.elim hx⟩
  | pi small obs =>
    obtain ⟨args, funs⟩ := pair_near rel
    cases dom.reflect small args
    exact finite small.correct fam obs funs
  | over obs =>
    obtain ⟨args, funs⟩ := pair_near rel
    cases (dom.sort_eq (n := 0) args).trans first_level
    exact first fam obs funs
  | branch cond arm =>
    rcases rel with le | le
    · obtain ⟨_, hit⟩ := pair_hit a b
      exact False.elim (Nat.ne_of_gt (selected_high (le hit)) (pair_color hit))
    · obtain ⟨_, hit⟩ := (Small.branch cond arm).hit
      exact False.elim (Nat.ne_of_gt (selected_high hit) (pair_color (le hit)))
  | join _ _ ih ik => exact (Prime.near (prime_pair _ _) rel).elim ih ik

theorem of_decode (h : large.Decode graph x X) : View x X := by
  induction h with
  | ground g => obtain ⟨_, small, rfl⟩ := g; exact .small small
  | sort n => exact .sort n
  | pi _ _ _ ih ik => exact .pi ih ik (reflect_pi ih ik)

end View

/-- Every sorted pair reserved by the small graph already has its exact
uniform section space. This is a theorem about `graph`, not an assumption. -/
theorem factors : large.Factors graph := by
  rintro a b _ X Y ⟨t, h, rfl⟩ dom fam
  exact (View.reflect_pi (View.of_decode dom) (fun x hx => View.of_decode (fam x hx)) h
    (.inl (le_refl _))).symm

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Tables.Dependent
