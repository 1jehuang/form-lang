import FormLang.Stage2.TermUniverseTruth

/-!
# Saturation in the presence of larger universes

If a scalar code and a decoded code are comparable then the second is a
scalar too, with the same truth value. This requires the shape of the large
product constructor, not just determinism of scalar decoding. In particular
an arbitrary *sorted* map out of `Prop` can be tested for scalar-valuedness
and universal truth at the two bits, even when its given sort is positive.
-/
namespace FormLang.Stage2.TermKernel.OrderedAlgebra

open SeparatedAlgebra
universe u
variable {D : Type u} [LE D] {A : OrderedAlgebra D}
  {a b c d x y z : D} {P : Prop} {X : D → Prop} {n : Nat}

/-- A sorted observation comparable to a universe must be that universe. -/
theorem near_sort (h : A.Decode A.scalars x X) (rel : Near x (A.univ n)) : x = A.univ n := by
  cases h with
  | ground g =>
    obtain ⟨_, p, _⟩ := g
    exact False.elim (p.not_sort rel)
  | sort m =>
    rcases rel with le | le <;> cases A.univ_le le <;> rfl
  | pi _ _ _ =>
    exact False.elim (rel.elim (A.prod_not_le_univ _ _ _) (A.univ_not_le_prod _ _ _))

/-- An arbitrary proposition code is known to the scalar graph. -/
theorem Truth.in_scalars (h : A.Truth x P) : carrier A.scalars x := ⟨_, h.graph⟩

/-- Saturation through a *decoded* observation. The conclusion is stronger
than agreement of two already scalar observations. -/
theorem Truth.saturate (p : A.Truth x P) (h : A.Decode A.scalars y X)
    (rel : Near x y) : A.Truth y P := by
  induction p generalizing y X with
  | bit v =>
    cases h with
    | ground g =>
      obtain ⟨_, k, _⟩ := g
      exact k.bit_eq rel.flip ▸ k
    | sort _ => exact False.elim ((Truth.bit v).not_sort rel)
    | pi _ _ _ => exact False.elim (rel.elim (A.bit_not_le_prod _ _ _) (A.prod_not_le_bit _ _ _))
  | pi p q stamp ih ik =>
    cases h with
    | ground g =>
      obtain ⟨_, k, _⟩ := g
      exact k.agree (.pi p q stamp) rel.flip ▸ k
    | sort _ => exact False.elim (stamp.not_sort rel)
    | @pi a b X Y _ dom family =>
      obtain ⟨args, funs⟩ := stamp.compare (Stamp.raw (P := True)) rel
      have hp := ih dom args
      have same := Decode.ground_inv A.scalars_separated dom hp.graph
      cases same
      exact .pi hp (fun t r => ik t r (family r t) (near_app A funs r)) .raw
  | all q stamp ih =>
    cases h with
    | ground g =>
      obtain ⟨_, k, _⟩ := g
      exact k.agree (.all q stamp) rel.flip ▸ k
    | sort _ => exact False.elim (stamp.not_sort rel)
    | @pi a b X Y _ dom family =>
      obtain ⟨args, funs⟩ := stamp.compare (Stamp.raw (P := True)) rel
      have eq := near_sort dom args.flip
      subst a
      have same := Decode.sort_inv A.scalars_separated dom rfl
      cases same
      exact .all (fun v => ih v (family _ (Truth.bit v).in_scalars) (near_app A funs _)) .raw

/-- Comparable decoded codes have identical extensions, including when
they are initially presented at different positive levels. -/
theorem near_extension {Y : D → Prop} (h : A.Decode A.scalars x X)
    (k : A.Decode A.scalars y Y) (rel : Near x y) : X = Y := by
  induction h generalizing y Y with
  | ground g =>
    obtain ⟨_, t, rfl⟩ := g
    exact (Decode.ground_inv A.scalars_separated k (t.saturate k rel).graph).symm
  | sort _ => exact (Decode.sort_inv A.scalars_separated k (near_sort k rel.flip)).symm
  | pi free dom family ih ik =>
    cases k with
    | ground g =>
      obtain ⟨_, t, _⟩ := g
      exact False.elim (free (t.saturate (.pi free dom family) rel.flip).in_scalars)
    | sort _ => exact False.elim (Stamp.not_sort (Stamp.raw (P := True)) rel)
    | pi _ dom' family' =>
      obtain ⟨args, funs⟩ := Stamp.compare (Stamp.raw (A := A) (P := True))
        (Stamp.raw (P := True)) rel
      cases ih dom' args
      have same := fun x hx => ik x hx (family' x hx) (near_app A funs x)
      exact funext fun _ => propext ⟨fun f x hx => same x hx ▸ f x hx,
        fun f x hx => (same x hx).symm ▸ f x hx⟩

/-- Scalar-valuedness at probes propagates to the entire sorted domain. -/
theorem truth_transfer {Q : Bool → Prop}
    (probes : ∀ v, A.Truth (A.app b (A.bit v)) (Q v))
    (sorted : ∀ x, carrier A.scalars x → carrier (A.Decode A.scalars) (A.app b x))
    (hx : carrier A.scalars x) : ∃ v, A.Truth (A.app b x) (Q v) := by
  obtain ⟨_, _, p, _⟩ := hx
  obtain ⟨v, y, xy, vy, k⟩ := p.connected
  obtain ⟨_, sy⟩ := sorted y k.in_scalars
  obtain ⟨_, sx⟩ := sorted x p.in_scalars
  have ty := (probes v).saturate sy (.inl (A.app_mono (A.refl b) vy))
  exact ⟨v, ty.saturate sx (.inr (A.app_mono (A.refl b) xy))⟩

/-- Inversion for the probe-defined scalar product over `Prop`, on any
family which in fact decodes at all arguments. -/
theorem all_inversion {Q : Bool → Prop}
    (probes : ∀ v, A.Truth (A.app b (A.bit v)) (Q v))
    (sorted : ∀ x, carrier A.scalars x → carrier (A.Decode A.scalars) (A.app b x)) :
    ∃ Y : D → D → Prop, (∀ x, carrier A.scalars x → A.scalars (A.app b x) (Y x)) ∧
      (fun _ => ∀ v, Q v) = A.sections (carrier A.scalars) Y := by
  let Y (x r : D) := A.realizes A.scalars r (A.app b x)
  have fiber {x P} (t : A.Truth (A.app b x) P) : Y x = fun _ => P :=
    funext fun _ => propext (realizes_iff A.scalars_separated (.ground t.graph))
  refine ⟨Y, ?_, funext fun f => propext ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨v, t⟩ := truth_transfer probes sorted hx
    exact ⟨_, t, fiber t⟩
  · intro h x hx
    obtain ⟨v, t⟩ := truth_transfer probes sorted hx
    exact (fiber t).symm ▸ h v
  · intro h v
    have atBit := h _ (Truth.bit v).in_scalars
    rw [fiber (probes v)] at atBit
    exact atBit

theorem scalars_invert (A : OrderedAlgebra D) : A.Inverts A.scalars := by
  rintro a b Z ⟨P, h, rfl⟩
  generalize eq : A.prod a b = c at h
  cases h with
  | bit v =>
    apply False.elim
    apply A.prod_not_le_bit a b v
    rw [eq]
    exact A.refl _
  | @pi a' b' _ P Q dom family stamp =>
    obtain ⟨rfl, rfl⟩ := stamp.raw_inv eq.symm
    refine ⟨_, .ground dom.graph, fun _ => ⟨fun x _ => Q x,
      fun x p => (family p x).graph, funext fun _ => propext ?_⟩⟩
    exact ⟨fun h x p => h p x, fun h p x => h x p⟩
  | all probes stamp =>
    obtain ⟨rfl, rfl⟩ := stamp.raw_inv eq.symm
    exact ⟨_, .sort 0, all_inversion probes⟩

end FormLang.Stage2.TermKernel.OrderedAlgebra
