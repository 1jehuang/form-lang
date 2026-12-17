import FormLang.Stage2.TermAlgebraOrdered

/-!
# Finite joins of realizer observations

Joining functions acts pointwise. More subtly, a product cannot be
manufactured by joining two incomplete descriptions, even when neither
operand is a code. To see this, intersect the two continuations witnessing
the missing tests. Intersection still tests the pair since application
preserves binary intersections in the function position.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered

variable {x y z a b : D} {i : Nat}

def unionD (x y : D) : D where
  has t := x.has t ∨ y.has t
  closed h := Or.imp (x.closed h) (y.closed h)

def interD (x y : D) : D where
  has t := x.has t ∧ y.has t
  closed h e := ⟨x.closed h e.1, y.closed h e.2⟩

theorem into_union_left (x y : D) : x ≤ unionD x y := fun hx => .inl hx

theorem into_union_right (x y : D) : y ≤ unionD x y := fun hy => .inr hy

theorem union_le (h : x ≤ z) (k : y ≤ z) : unionD x y ≤ z :=
  fun e => e.elim (fun hx => h hx) (fun hy => k hy)

theorem inter_le_left (x y : D) : interD x y ≤ x := fun h => h.1

theorem inter_le_right (x y : D) : interD x y ≤ y := fun h => h.2

theorem app_union (x y z : D) : app (unionD x y) z = unionD (app x z) (app y z) := by
  apply le_antisymm
  · rintro t ⟨a, hx | hy, h⟩
    · exact .inl ⟨a, hx, h⟩
    · exact .inr ⟨a, hy, h⟩
  · exact union_le (mono_left (into_union_left x y) _) (mono_left (into_union_right x y) _)

theorem app_inter (x y z : D) : app (interD x y) z = interD (app x z) (app y z) := by
  apply le_antisymm
  · exact fun hit => ⟨mono_left (inter_le_left _ _) _ hit, mono_left (inter_le_right _ _) _ hit⟩
  · rintro t ⟨⟨p, hx, hp⟩, ⟨q, hy, hq⟩⟩
    refine ⟨p ++ q, ⟨x.closed (.arr ?_ .refl) hx, y.closed (.arr ?_ .refl) hy⟩, hp.append hq⟩
    · exact fun t ht => ⟨t, List.mem_append.mpr (.inl ht), .refl⟩
    · exact fun t ht => ⟨t, List.mem_append.mpr (.inr ht), .refl⟩

private theorem atom_entails : ∀ t : Token, Token.Entails (.atom t.color) t
  | .atom _ => .refl
  | .arr _ t => .trans .expand (.nil (atom_entails t))

theorem tag_below : tag i ≤ x ↔ x.has (.atom i) := by
  constructor
  · exact fun h => h (t := .atom i) rfl
  · intro h t ht
    have eq : t.color = i := ht
    exact x.closed (atom_entails t) (eq.symm ▸ h)

theorem tag_prime (h : tag i ≤ unionD x y) : tag i ≤ x ∨ tag i ≤ y :=
  (tag_below.mp h).imp tag_below.mpr tag_below.mpr

/-- The color-2 observations on continuations recover not only comparison
of two pairs, but comparison with an arbitrary element. -/
theorem pair_below : pair a b ≤ x ↔
    ∀ k, (app (app k a) b).has (.atom 2) → (app x k).has (.atom 2) := by
  constructor
  · exact fun h k hit => mono_left h k ((projected ..).mpr hit)
  · intro h
    have below (k : D) : app (pair a b) k ≤ app x k := by
      rw [pair_eq, app_lam (F := result a b) (continuous (.app (.app .id (.const a)) (.const b)) _)]
      exact fun hit => tag_below.mpr (h k hit.2) hit.1
    intro t ht
    cases t with
    | atom n =>
      apply x.closed .fold
      exact (app_point ..).mp (below _ ((app_point ..).mpr ((pair a b).closed .expand ht)))
    | arr l t => exact (app_point ..).mp (below _ ((app_point ..).mpr ht))

/-- Primality holds for *all* operands, not merely for already-decoded
products or for the dedicated bit bridges. -/
theorem pair_prime (h : pair a b ≤ unionD x y) : pair a b ≤ x ∨ pair a b ≤ y := by
  by_cases hx : pair a b ≤ x
  · exact .inl hx
  right
  rw [pair_below] at hx ⊢
  obtain ⟨k, hk⟩ := Classical.not_forall.mp hx
  have hit : (app (app k a) b).has (.atom 2) := Classical.byContradiction fun n =>
    hk fun e => False.elim (n e)
  intro l hl
  have two := pair_below.mp h (interD k l) (by rw [app_inter, app_inter]; exact ⟨hit, hl⟩)
  rw [app_union] at two
  rcases two with left | right
  · exact False.elim (hk fun _ => mono_right x (inter_le_left _ _) left)
  · exact mono_right y (inter_le_right _ _) right

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered
