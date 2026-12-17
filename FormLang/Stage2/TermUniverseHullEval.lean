import FormLang.Stage2.TermUniverseHull
import FormLang.Stage2.TermModelEval

/-!
# Denotations commute with the countable embedding

Testing two functions only on hull elements does not by itself prove
ambient equality. Instead we relate the two interpretations of open
polynomials, prove closure under abstraction with S and K, and then use
extensionality on the *whole* carrier of each interpretation separately.
The result applies to raw terms and does not require a typing premise.
-/
namespace FormLang.Stage2.TermKernel.Model.Hull

universe u
variable {D : Type u} {M : Model D} {e t : D} (H : M.Hull e t)

private inductive Related : ((Nat → Nat) → Nat) → ((Nat → D) → D) → Prop where
  | const {n x} : H.d n = x → Related (fun _ => n) (fun _ => x)
  | var (i : Nat) : Related (fun ρ => ρ i) (fun ρ => ρ i)
  | app {f g a b} : Related f g → Related a b →
      Related (fun ρ => H.model.app (f ρ) (a ρ)) (fun ρ => M.app (g ρ) (b ρ))

variable {H} {f : (Nat → Nat) → Nat} {g : (Nat → D) → D}

private theorem Related.map (h : H.Related f g) (ρ : Nat → Nat) : H.d (f ρ) = g (H.d ∘ ρ) := by
  induction h with
  | const eq => exact eq
  | var => rfl
  | app _ _ ih ik => rw [H.app, ih, ik]

private theorem Related.curry (h : H.Related f g) :
    ∃ a b, H.Related a b ∧ (∀ ρ x, H.model.app (a ρ) x = f (push x ρ)) ∧
      ∀ ρ x, M.app (b ρ) x = g (push x ρ) := by
  induction h with
  | const eq => exact ⟨_, _, .app (.const H.K) (.const eq), fun _ _ => H.model.appK _ _,
      fun _ _ => M.appK _ _⟩
  | var i =>
    match i with
    | 0 => exact ⟨_, _, .app (.const H.K) (.var 0), fun _ _ => H.model.appK _ _,
        fun _ _ => M.appK _ _⟩
    | 1 => exact ⟨_, _, .app (.app (.const H.S) (.const H.K)) (.const H.K),
        fun _ _ => (H.model.appS _ _ _).trans (H.model.appK _ _),
        fun _ _ => (M.appS _ _ _).trans (M.appK _ _)⟩
    | j+2 => exact ⟨_, _, .app (.const H.K) (.var (j+1)), fun _ _ => H.model.appK _ _,
        fun _ _ => M.appK _ _⟩
  | app _ _ ih ik =>
    obtain ⟨_, _, left, hl, gl⟩ := ih
    obtain ⟨_, _, right, hr, gr⟩ := ik
    refine ⟨_, _, .app (.app (.const H.S) left) right, ?_, ?_⟩
    · intro ρ x
      rw [H.model.appS, hl, hr]
    · intro ρ x
      rw [M.appS, gl, gr]

private theorem Related.abs {p : Term}
    (h : H.Related (fun ρ => H.model.eval ρ p) (fun ρ => M.eval ρ p)) :
    H.Related (fun ρ => H.model.abs ρ p) (fun ρ => M.abs ρ p) := by
  obtain ⟨a, b, rel, small, large⟩ := h.curry
  have eq : a = fun ρ => H.model.abs ρ p := by
    funext ρ
    apply H.model.extensional
    intro x
    exact (small ρ x).trans (H.model.app_abs ρ p x).symm
  have eq' : b = fun ρ => M.abs ρ p := by
    funext ρ
    apply M.extensional
    intro x
    exact (large ρ x).trans (M.app_abs ρ p x).symm
  rw [← eq, ← eq']
  exact rel

variable (H)

private theorem related_eval (p : Term) :
    H.Related (fun ρ => H.model.eval ρ p) (fun ρ => M.eval ρ p) := by
  induction p with
  | var i => exact .var i
  | sort i => exact .const (H.univ i)
  | pi _ _ ih ik => exact .app (.app (.const H.prodCode) ih) ik.abs
  | lam _ _ _ ih => exact ih.abs
  | app _ _ ih ik => exact .app ih ik

theorem eval (ρ : Nat → Nat) (p : Term) :
    H.d (H.model.eval ρ p) = M.eval (H.d ∘ ρ) p := (H.related_eval p).map ρ

theorem abs (ρ : Nat → Nat) (p : Term) :
    H.d (H.model.abs ρ p) = M.abs (H.d ∘ ρ) p := (H.related_eval p).abs.map ρ

theorem eval_holds (ρ : Nat → Nat) (p : Term) :
    H.model.Holds (H.model.eval ρ p) ↔ M.Holds (M.eval (H.d ∘ ρ) p) := by
  rw [H.holds, H.eval]

/-- The ambient environment may even lie outside the submodel when the
term is closed. Truth is preserved *and reflected*. -/
theorem closed_holds {p : Term} (sc : p.Scoped 0) (ρ : Nat → Nat) (τ : Nat → D) :
    H.model.Holds (H.model.eval ρ p) ↔ M.Holds (M.eval τ p) := by
  rw [H.eval_holds, M.eval_closed sc (H.d ∘ ρ) τ]

end FormLang.Stage2.TermKernel.Model.Hull
