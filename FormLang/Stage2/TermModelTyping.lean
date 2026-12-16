import FormLang.Stage2.TermModelEval
import FormLang.Stage2.TermModelFormation

/-!
# Relative soundness for arbitrary open kernel derivations

A `Model.Typed` environment assigns inhabitants to the actual one-based
lookups of a well-formed dependent telescope. Domain formation is expressed
by the original `Typing`, not by a semantic adequacy hypothesis. It matters:
`Typing.var` alone accepts a lookup in an arbitrary list of raw terms.

`Typing.sound` uses the recovered formation proofs to justify every use of
the algebra's product law. `Typing.mem_pi_iff` recovers the exact pointwise
meaning of a product even through conversion. None of these results requires
a semantic inversion principle on codes or a normalization assumption.
-/
namespace FormLang.Stage2.TermKernel

/-- The most recent entry is a type in the preceding context. -/
inductive ContextTyped : List Term → Prop where
  | nil : ContextTyped []
  | cons {Γ a i} : ContextTyped Γ → Typing Γ a (.sort i) → ContextTyped (a :: Γ)

universe u
variable {D : Type u} {M : Model D} {Γ : List Term} {ρ : Nat → D}
  {t a b p : Term} {i j k : Nat} {x : D}

theorem ContextTyped.regular (ctx : ContextTyped Γ) : Model.Regular.Context Γ := by
  induction ctx with
  | nil => exact Model.Regular.Context.empty
  | cons _ dom ih => exact ih.cons (dom.regular ih)

namespace Model

/-- `Binding` already raises each stored domain to the full context. -/
def Realizes (M : Model D) (Γ : List Term) (ρ : Nat → D) : Prop :=
  ∀ {i a}, Binding Γ i a → M.mem (ρ i) (M.eval ρ a)

theorem Realizes.cons (env : M.Realizes Γ ρ) (arg : M.mem x (M.eval ρ a)) :
    M.Realizes (a :: Γ) (push x ρ) := by
  intro i b hit
  cases hit with
  | here => rw [eval_weaken]; exact arg
  | @there _ j _ _ q =>
    have old : push x ρ (j+1) = ρ j := by cases q <;> rfl
    rw [old, eval_weaken]
    exact env q

structure Typed (M : Model D) (Γ : List Term) (ρ : Nat → D) : Prop where
  context : ContextTyped Γ
  values : M.Realizes Γ ρ

theorem Typed.empty : M.Typed [] ρ := ⟨.nil, by intro i a p; cases p⟩

theorem Typed.cons (env : M.Typed Γ ρ) (dom : Typing Γ a (.sort i)) (arg : M.mem x (M.eval ρ a)) :
    M.Typed (a :: Γ) (push x ρ) := ⟨.cons env.context dom, Model.Realizes.cons env.values arg⟩

/-- Transfer the external product law to a represented family. The sort of
its codomain is uniform on all semantic inputs, including non-denotable ones. -/
theorem eval_product (dom : M.mem (M.eval ρ a) (M.univ i))
    (cod : ∀ x, M.mem x (M.eval ρ a) → M.mem (M.eval (push x ρ) b) (M.univ j)) :
    M.mem (M.eval ρ (.pi a b)) (M.univ (piLevel i j)) ∧
    ∀ f, M.mem f (M.eval ρ (.pi a b)) ↔
      ∀ x, M.mem x (M.eval ρ a) → M.mem (M.app f x) (M.eval (push x ρ) b) := by
  have family : ∀ x, M.mem x (M.eval ρ a) → M.mem (M.app (M.abs ρ b) x) (M.univ j) := by
    simpa only [app_abs] using cod
  refine ⟨(M.product dom family).1, fun f => ?_⟩
  simpa only [eval_pi, app_abs] using mem_prod (f := f) dom family

/-- Both introduction and elimination use `eval_product`, with formation
of the domain and every fiber supplied by independent induction hypotheses. -/
theorem Regular.sound (h : Regular Γ t a) (env : M.Realizes Γ ρ) :
    M.mem (M.eval ρ t) (M.eval ρ a) := by
  induction h generalizing ρ with
  | sort => exact M.successor _
  | var hit => exact env hit
  | pi _ _ ha hb =>
    exact (eval_product (ha env) (fun x arg => hb (env.cons arg))).1
  | lam _ _ _ ha hb ht =>
    have prod := eval_product (ha env) (fun x arg => hb (env.cons arg))
    apply (prod.2 _).mpr
    intro x arg
    rw [eval_lam, app_abs]
    exact ht (env.cons arg)
  | app _ _ _ _ ha hb hf hx =>
    have prod := eval_product (ha env) (fun x arg => hb (env.cons arg))
    rw [eval_app, eval_subst_zero]
    exact (prod.2 _).mp (hf env) _ (hx env)
  | convert _ _ eq ht _ =>
    rw [← M.eval_conv eq]
    exact ht env

end Model

/-- The fundamental lemma for the full declarative kernel. -/
theorem Typing.sound (h : Typing Γ t a) (env : M.Typed Γ ρ) :
    M.mem (M.eval ρ t) (M.eval ρ a) :=
  (h.regular env.context.regular).sound env.values

/-- Every type in a judgment is itself a code, even when the rule did
not supply a separate derivation of formation. -/
theorem Typing.sorted (h : Typing Γ t a) (env : M.Typed Γ ρ) :
    ∃ i, M.mem (M.eval ρ a) (M.univ i) := by
  have ctx : Model.Regular.Context Γ := env.context.regular
  obtain ⟨i, formed⟩ := (h.regular ctx).formation ctx
  exact ⟨i, formed.sound env.values⟩

/-- The common reduct is a product and inherits the given sort. Its parts
have the same interpretations as the requested domain and family. Thus we
never need to assume that arbitrary beta expansions are themselves typed. -/
theorem Typing.pi_sorts (formed : Typing Γ p (.sort k)) (env : M.Typed Γ ρ)
    (eq : Conv p (.pi a b)) :
    ∃ i j, piLevel i j = k ∧ M.mem (M.eval ρ a) (M.univ i) ∧
      ∀ x, M.mem x (M.eval ρ a) → M.mem (M.eval (Model.push x ρ) b) (M.univ j) := by
  obtain ⟨_, red, other⟩ := eq.join
  obtain ⟨_, _, rfl, ha, hb⟩ := other.pi_inv
  have ctx : Model.Regular.Context Γ := env.context.regular
  obtain ⟨i, j, dom, cod, level⟩ := ((formed.regular ctx).reduce ctx red).pi_inv
  rw [M.eval_red ha]
  refine ⟨i, j, Term.sort.inj (level.eq_of_normal trivial trivial), dom.sound env.values, ?_⟩
  intro x arg
  rw [M.eval_red hb]
  exact cod.sound (Model.Realizes.cons env.values arg)

/-- Exact membership for any formed product, not just one produced by
the checker. Use `Conv.refl` when the given type is already a product. -/
theorem Typing.mem_pi_iff (formed : Typing Γ p (.sort k)) (env : M.Typed Γ ρ)
    (eq : Conv p (.pi a b)) (f : D) :
    M.mem f (M.eval ρ p) ↔
      ∀ x, M.mem x (M.eval ρ a) → M.mem (M.app f x) (M.eval (Model.push x ρ) b) := by
  obtain ⟨_, _, _, dom, cod⟩ := formed.pi_sorts env eq
  rw [M.eval_conv eq]
  exact (Model.eval_product dom cod).2 f

end FormLang.Stage2.TermKernel
