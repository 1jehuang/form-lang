import FormLang.Stage2.TermOpaqueTransport

/-!
# Extensional SK polynomials on arbitrary environments

The operations generating the carrier are exactly the projections, K, S
and application. Equality is equality as functions on **all** assignments,
not equality of expressions. An arbitrary constant realizer is not a
polynomial generator: it need not respect the palette transfer laws.
-/
namespace FormLang.Stage2.TermKernel.TermOpaque

abbrev Env := Nat → TermAlgebra.D

inductive Polynomial : (Env → TermAlgebra.D) → Prop where
  | proj (i : Nat) : Polynomial (fun ρ => ρ i)
  | k : Polynomial (fun _ => TermAlgebra.K)
  | s : Polynomial (fun _ => TermAlgebra.S)
  | app {f g} : Polynomial f → Polynomial g →
      Polynomial (fun ρ => TermAlgebra.app (f ρ) (g ρ))

structure D where
  eval : Env → TermAlgebra.D
  polynomial : Polynomial eval

namespace D

variable {f g : D} {n m : Nat}

theorem ext (h : ∀ ρ, f.eval ρ = g.eval ρ) : f = g := by
  cases f; cases g
  congr
  exact funext h

def proj (i : Nat) : D := ⟨fun ρ => ρ i, .proj i⟩
def K : D := ⟨fun _ => TermAlgebra.K, .k⟩
def S : D := ⟨fun _ => TermAlgebra.S, .s⟩
def app (f x : D) : D := ⟨fun ρ => TermAlgebra.app (f.eval ρ) (x.eval ρ),
  .app f.polynomial x.polynomial⟩

theorem appK (x y : D) : app (app K x) y = x :=
  ext fun ρ => TermAlgebra.appK (x.eval ρ) (y.eval ρ)

theorem appS (f g x : D) : app (app (app S f) g) x = app (app f x) (app g x) :=
  ext fun ρ => TermAlgebra.appS (f.eval ρ) (g.eval ρ) (x.eval ρ)

theorem transfer (f : D) {p : Palette} {ρ σ : Env} (h : ∀ i, p.Rel (ρ i) (σ i)) :
    p.Rel (f.eval ρ) (f.eval σ) := by
  obtain ⟨e, he⟩ := f
  induction he with
  | proj i => exact h i
  | k => exact p.relK
  | s => exact p.relS
  | app _ _ ih ik => exact ih.app ik

/-- All labels used by this polynomial are strictly below `n`. -/
def Supported (f : D) (n : Nat) : Prop :=
  ∀ ρ σ : Env, (∀ i, i < n → ρ i = σ i) → f.eval ρ = f.eval σ

theorem Supported.mono (h : f.Supported n) (le : n ≤ m) : f.Supported m :=
  fun ρ σ eq => h ρ σ fun i lt => eq i (Nat.lt_of_lt_of_le lt le)

theorem finite_support (f : D) : ∃ n, f.Supported n := by
  unfold Supported
  obtain ⟨e, he⟩ := f
  induction he with
  | proj i => exact ⟨i+1, fun _ _ eq => eq i (Nat.lt_succ_self _)⟩
  | k | s => exact ⟨0, fun _ _ _ => rfl⟩
  | app _ _ ih ik =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ik
    refine ⟨max n m, fun ρ σ eq => ?_⟩
    have left := hn ρ σ fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))
    have right := hm ρ σ fun i hi => eq i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))
    exact (congrArg (TermAlgebra.app · _) left).trans (congrArg (TermAlgebra.app _) right)

/-- Simultaneous polynomial substitution, including renaming by `proj ∘ r`. -/
def subst (σ : Nat → D) (f : D) : D where
  eval ρ := f.eval fun i => (σ i).eval ρ
  polynomial := by
    obtain ⟨e, he⟩ := f
    induction he with
    | proj i => exact (σ i).polynomial
    | k => exact .k
    | s => exact .s
    | app _ _ ih ik => exact .app ih ik

theorem subst_proj (σ : Nat → D) (i : Nat) : subst σ (proj i) = σ i := rfl

theorem subst_app (σ : Nat → D) (f x : D) : subst σ (app f x) = app (subst σ f) (subst σ x) := rfl

theorem subst_comp (σ τ : Nat → D) (f : D) :
    subst σ (subst τ f) = subst (subst σ ∘ τ) f := rfl

theorem Supported.subst_eq (h : f.Supported n) {σ τ : Nat → D}
    (eq : ∀ i, i < n → σ i = τ i) : subst σ f = subst τ f :=
  ext fun ρ => h _ _ fun i hi => congrArg (fun x => x.eval ρ) (eq i hi)

/-- A single fresh argument tests equality at every actual argument. -/
theorem fresh_ext (hf : f.Supported n) (hg : g.Supported n)
    (eq : app f (proj n) = app g (proj n)) : f = g := by
  apply ext
  intro ρ
  apply TermAlgebra.extensional
  intro x
  let σ : Env := fun i => if i = n then x else ρ i
  have keep (i : Nat) (hi : i < n) : σ i = ρ i := ite_eq_right (Nat.ne_of_lt hi)
  have e : TermAlgebra.app (f.eval σ) (σ n) = TermAlgebra.app (g.eval σ) (σ n) :=
    congrArg (fun a => a.eval σ) eq
  rw [hf σ ρ keep, hg σ ρ keep, show σ n = x from ite_eq_left rfl] at e
  exact e

theorem extensional (h : ∀ x, app f x = app g x) : f = g := by
  obtain ⟨n, hn⟩ := f.finite_support
  obtain ⟨m, hm⟩ := g.finite_support
  exact fresh_ext (hn.mono (Nat.le_max_left n m)) (hm.mono (Nat.le_max_right n m)) (h _)

end D
end FormLang.Stage2.TermKernel.TermOpaque
