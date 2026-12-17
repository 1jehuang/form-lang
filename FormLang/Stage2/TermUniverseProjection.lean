import FormLang.Stage2.TermUniverseJoins

/-!
# Inspecting product names by finite ordered observations

The product constructor of `Ordered.instanceD` does not return an ordinary
Church pair. It returns only a single color on certain continuations.
Nevertheless, both projections are represented operations on the entire
algebra. On non-products we make no assertions about their result.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered

variable {t u : Token} {F G : D → D}

theorem lam_mono (h : ∀ x, F x ≤ G x) : lam F ≤ lam G :=
  fun ⟨l, hl, hx⟩ => ⟨l, hl, h _ hx⟩

private theorem test_mono (e : Token.Entails t u) (x : D) : test t x ≤ test u x :=
  fun h => ⟨h.1, x.closed e h.2⟩

private def leftTest (t : Token) := lam fun a => app K (test t a)
private def rightTest (t : Token) := app K (lam (test t))

def readLeft (x : D) : D where
  has t := (app x (leftTest t)).has (.atom 2)
  closed e := mono_right x (lam_mono fun a => mono_right K (test_mono e a))

def readRight (x : D) : D where
  has t := (app x (rightTest t)).has (.atom 2)
  closed e := mono_right x (mono_right K (lam_mono (test_mono e)))

theorem readLeft_cont : Continuous readLeft := fun x t =>
  (Continuous.app .id (.const (leftTest t))) x (.atom 2)

theorem readRight_cont : Continuous readRight := fun x t =>
  (Continuous.app .id (.const (rightTest t))) x (.atom 2)

theorem readLeft_pair (a b : D) : readLeft (pair a b) = a := by
  apply D.ext
  intro t
  change (app (pair a b) (leftTest t)).has (.atom 2) ↔ _
  rw [projected, leftTest, app_lam (.app (.const K) (continuous .id _)), appK]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem readRight_pair (a b : D) : readRight (pair a b) = b := by
  apply D.ext
  intro t
  change (app (pair a b) (rightTest t)).has (.atom 2) ↔ _
  rw [projected, rightTest, appK, app_lam (continuous .id _)]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

theorem readLeft_tag {n : Nat} (ne : n ≠ 2) (t : Token) : ¬ (readLeft (tag n)).has t := by
  change ¬ (app (tag n) (leftTest t)).has (.atom 2)
  rw [app_tag]
  exact Ne.symm ne

/-- The loaded continuation is represented, not a meta-level decomposition
of a realizer by propositional case distinction. -/
theorem product_projections : ∃ l r, ∀ a b, app l (pair a b) = a ∧ app r (pair a b) = b :=
  ⟨lam readLeft, lam readRight, fun a b =>
    ⟨(app_lam readLeft_cont _).trans (readLeft_pair a b),
      (app_lam readRight_cont _).trans (readRight_pair a b)⟩⟩

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered
