import FormLang.Core

/-!
# Generic lower-bound lemmas: what zero usage of a resource implies

* `zero_preserves`: if every operation that uses none of resource `r` preserves
  a reflexive, transitive relation, then every program that uses none of `r`
  preserves it. "No TLB flush ⇒ the TLB is unchanged" and "no page-table write ⇒
  the page table is unchanged" are instances; they give lower bounds of 1.
* `dominated`: if every operation uses at least as much of `a` as of `b`, so does
  every program.
-/

namespace FormLang
variable {R : Type} {Op St : Type}

theorem zero_preserves (step : Op → St → St × Cost R) (r : R) (Pres : St → St → Prop)
    (hrefl : ∀ s, Pres s s) (htrans : ∀ a b c, Pres a b → Pres b c → Pres a c)
    (hop : ∀ o s, (step o s).2.get r = 0 → Pres s (step o s).1) :
    ∀ P s, (exec step P s).2.get r = 0 → Pres s (exec step P s).1 := by
  have hseq : ∀ {f g : St → St × Cost R},
      (∀ s, (f s).2.get r = 0 → Pres s (f s).1) → (∀ s, (g s).2.get r = 0 → Pres s (g s).1) →
      ∀ s, (seqC f g s).2.get r = 0 → Pres s (seqC f g s).1 := by
    intro f g hf hg s h
    simp only [seqC, Cost.add_get] at *
    exact htrans _ _ _ (hf s (by omega)) (hg _ (by omega))
  have hiter : ∀ {f : St → St × Cost R}, (∀ s, (f s).2.get r = 0 → Pres s (f s).1) →
      ∀ n s, (iterC f n s).2.get r = 0 → Pres s (iterC f n s).1 := by
    intro f hf n
    induction n with
    | zero => intro s _; exact hrefl s
    | succ n ih => exact hseq hf ih
  intro P
  induction P with
  | op o => exact hop o
  | skip => intro s _; exact hrefl s
  | seq p q hp hq => exact hseq hp hq
  | ite c p q hp hq => intro s; simp only [exec]; cases c s; exact hq s; exact hp s
  | rep n p hp => exact hiter hp n

/-- Additive measures on costs (e.g. one resource, or a sum of resources). -/
def Additive (g : Cost R → Nat) : Prop := g 0 = 0 ∧ ∀ x y, g (x + y) = g x + g y

theorem dominated (step : Op → St → St × Cost R) {g h : Cost R → Nat}
    (hg : Additive g) (hh : Additive h) (hop : ∀ o s, h (step o s).2 ≤ g (step o s).2) :
    ∀ P s, h (exec step P s).2 ≤ g (exec step P s).2 := by
  have hseq : ∀ {f k : St → St × Cost R}, (∀ s, h (f s).2 ≤ g (f s).2) →
      (∀ s, h (k s).2 ≤ g (k s).2) → ∀ s, h (seqC f k s).2 ≤ g (seqC f k s).2 := by
    intro f k hf hk s; simp only [seqC]; rw [hg.2, hh.2]; exact Nat.add_le_add (hf s) (hk _)
  have hiter : ∀ {f : St → St × Cost R}, (∀ s, h (f s).2 ≤ g (f s).2) →
      ∀ n s, h (iterC f n s).2 ≤ g (iterC f n s).2 := by
    intro f hf n
    induction n with
    | zero => intro s; show h 0 ≤ g 0; rw [hg.1, hh.1]; exact Nat.le_refl _
    | succ n ih => exact hseq hf ih
  intro P
  induction P with
  | op o => exact hop o
  | skip => intro s; show h 0 ≤ g 0; rw [hg.1, hh.1]; exact Nat.le_refl _
  | seq p q hp hq => exact hseq hp hq
  | ite c p q hp hq => intro s; simp only [exec]; cases c s; exact hq s; exact hp s
  | rep n p hp => exact hiter hp n

theorem additive_get (r : R) : Additive (fun c : Cost R => c.get r) := ⟨rfl, fun _ _ => rfl⟩

theorem additive_add {g h : Cost R → Nat} (hg : Additive g) (hh : Additive h) :
    Additive (fun c => g c + h c) :=
  ⟨by simp [hg.1, hh.1], fun x y => by simp only [hg.2, hh.2]; omega⟩

end FormLang
