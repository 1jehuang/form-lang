import FormLang.Stage2.TermModelAlgebra
import FormLang.Stage2.TermRules

/-!
# Interpreting the one-based term language by bracket abstraction

Compile to polynomials in the algebra (constants, projections and application).
S and K suffice to bind a variable in *these* expressions. There is no map
representing arbitrary set-theoretic functions `D → D`. Lambda annotations
are erased. Products use the internal constructor, applied to the domain
and a represented family. Equality under binders uses extensionality.

The shift, substitution, reduction and conversion lemmas are for arbitrary
raw terms, including intermediate terms in an untyped conversion zigzag.
-/
namespace FormLang.Stage2.TermKernel.Model

universe u
variable {D : Type u}

/-- Environments use the very same indices as terms. Index zero is never
bound, so even a malformed occurrence of zero is preserved by binding. -/
def push (x : D) (ρ : Nat → D) : Nat → D
  | 0 => ρ 0
  | 1 => x
  | i+2 => ρ (i+1)

private inductive Poly (D : Type u) where
  | const (x : D)
  | var (i : Nat)
  | ap (f x : Poly D)

variable (M : Model D)

private def runPoly (ρ : Nat → D) : Poly D → D
  | .const x => x
  | .var i => ρ i
  | .ap f x => M.app (runPoly ρ f) (runPoly ρ x)

/-- `S K K` represents the bound projection. All other projections are
constants with respect to the bound variable, with outer indices lowered. -/
private def bracket : Poly D → Poly D
  | .const x => .ap (.const M.K) (.const x)
  | .var 0 => .ap (.const M.K) (.var 0)
  | .var 1 => .ap (.ap (.const M.S) (.const M.K)) (.const M.K)
  | .var (i+2) => .ap (.const M.K) (.var (i+1))
  | .ap f x => .ap (.ap (.const M.S) (bracket f)) (bracket x)

private theorem bracket_beta (p : Poly D) (ρ : Nat → D) (x : D) :
    M.app (M.runPoly ρ (M.bracket p)) x = M.runPoly (push x ρ) p := by
  induction p with
  | const => exact M.appK _ _
  | var i =>
    match i with
    | 0 | _+2 => exact M.appK _ _
    | 1 => exact (M.appS M.K M.K x).trans (M.appK _ _)
  | ap _ _ hf hx => simp only [bracket, runPoly, M.appS, hf, hx]

private def compile : Term → Poly D
  | .sort i => .const (M.univ i)
  | .var i => .var i
  | .pi a b => .ap (.ap (.const M.prodCode) (compile a)) (M.bracket (compile b))
  | .lam _ b => M.bracket (compile b)
  | .app f x => .ap (compile f) (compile x)

def eval (ρ : Nat → D) (t : Term) : D := M.runPoly ρ (M.compile t)

def abs (ρ : Nat → D) (t : Term) : D := M.runPoly ρ (M.bracket (M.compile t))

@[simp] theorem eval_sort (ρ : Nat → D) (i : Nat) : M.eval ρ (.sort i) = M.univ i := rfl
@[simp] theorem eval_var (ρ : Nat → D) (i : Nat) : M.eval ρ (.var i) = ρ i := rfl
@[simp] theorem eval_pi (ρ : Nat → D) (a b : Term) :
    M.eval ρ (.pi a b) = M.prod (M.eval ρ a) (M.abs ρ b) := rfl
@[simp] theorem eval_lam (ρ : Nat → D) (a b : Term) :
    M.eval ρ (.lam a b) = M.abs ρ b := rfl
@[simp] theorem eval_app (ρ : Nat → D) (f x : Term) :
    M.eval ρ (.app f x) = M.app (M.eval ρ f) (M.eval ρ x) := rfl

/-- Beta for a represented family, on *every* element of the algebra. -/
@[simp] theorem app_abs (ρ : Nat → D) (b : Term) (x : D) :
    M.app (M.abs ρ b) x = M.eval (push x ρ) b := M.bracket_beta _ _ _

private theorem abs_congr {ρ τ : Nat → D} {a b : Term}
    (eq : ∀ x, M.eval (push x ρ) a = M.eval (push x τ) b) : M.abs ρ a = M.abs τ b := by
  apply M.extensional
  intro x
  rw [app_abs, app_abs, eq]

private theorem agree_push {ρ τ : Nat → D} {n : Nat}
    (agree : ∀ i, 0 < i → i ≤ n → ρ i = τ i) (x : D) :
    ∀ i, 0 < i → i ≤ n+1 → push x ρ i = push x τ i := by
  intro i pos le
  match i with
  | 0 => contradiction
  | 1 => rfl
  | i+2 => exact agree (i+1) (Nat.succ_pos _) (Nat.le_of_succ_le_succ le)

theorem eval_scoped {ρ τ : Nat → D} {t : Term} {n : Nat} (sc : t.Scoped n)
    (agree : ∀ i, 0 < i → i ≤ n → ρ i = τ i) : M.eval ρ t = M.eval τ t := by
  induction t generalizing ρ τ n with
  | sort => rfl
  | var i => exact agree i sc.1 sc.2
  | pi _ _ ha hb =>
    rw [eval_pi, eval_pi, ha sc.1 agree]
    exact congrArg (M.prod _) (M.abs_congr (fun x => hb sc.2 (agree_push agree x)))
  | lam _ _ _ hb => exact M.abs_congr (fun x => hb sc.2 (agree_push agree x))
  | app _ _ hf hx => rw [eval_app, eval_app, hf sc.1 agree, hx sc.2 agree]

theorem eval_closed {t : Term} (sc : t.Scoped 0) (ρ τ : Nat → D) : M.eval ρ t = M.eval τ t :=
  M.eval_scoped sc (fun _ pos le => False.elim (Nat.not_le_of_gt pos le))

/-! ## Environments for weakening and capture-avoiding substitution -/

/-- Skip `n` entries after the first `cut` binders. -/
def skip (ρ : Nat → D) (n cut i : Nat) : D := ρ (if i ≤ cut then i else i+n)

/-- Insert a value after the first `cut` binders. -/
def splice (ρ : Nat → D) (x : D) (cut i : Nat) : D :=
  if i ≤ cut then ρ i else if i = cut+1 then x else ρ (i-1)

private theorem skip_zero (ρ : Nat → D) : skip ρ 0 0 = ρ := by
  funext i
  simp [skip]

private theorem skip_push (ρ : Nat → D) (x : D) (n cut : Nat) :
    skip (push x ρ) n (cut+1) = push x (skip ρ n cut) := by
  funext i
  match i with
  | 0 | 1 => simp [skip, push]
  | i+2 =>
    by_cases h : i+1 ≤ cut <;>
      simp only [skip, push, Nat.succ_le_succ_iff, Nat.succ_add, h, ↓reduceIte]

private theorem skip_head (ρ : Nat → D) (x : D) (n : Nat) :
    skip (push x ρ) (n+1) 0 = skip ρ n 0 := by
  funext i
  cases i <;> simp [skip, push, Nat.succ_add]

private theorem splice_push (ρ : Nat → D) (x y : D) (cut : Nat) :
    splice (push x ρ) y (cut+1) = push x (splice ρ y cut) := by
  funext i
  match i with
  | 0 | 1 => simp [splice, push]
  | 2 => cases cut <;> rfl
  | i+3 => simp [splice, push]

theorem eval_shift (t : Term) (ρ : Nat → D) (n cut : Nat) :
    M.eval ρ (t.shift n cut) = M.eval (skip ρ n cut) t := by
  induction t generalizing ρ cut with
  | sort | var => rfl
  | pi _ _ ha hb =>
    rw [Term.shift, eval_pi, eval_pi, ha]
    exact congrArg (M.prod _) (M.abs_congr (fun x => by rw [hb, skip_push]))
  | lam _ _ _ hb =>
    rw [Term.shift, eval_lam, eval_lam]
    exact M.abs_congr (fun x => by rw [hb, skip_push])
  | app _ _ hf hx => rw [Term.shift, eval_app, eval_app, hf, hx]

theorem eval_weaken (t : Term) (ρ : Nat → D) (x : D) :
    M.eval (push x ρ) (t.shift 1 0) = M.eval ρ t := by
  rw [eval_shift, skip_head, skip_zero]

/-- Evaluate the inserted open term in the environment *outside* the
intervening binders. This is the semantic counterpart of raising it by `cut`. -/
theorem eval_subst (t x : Term) (ρ : Nat → D) (cut : Nat) :
    M.eval ρ (t.subst x cut) = M.eval (splice ρ (M.eval (skip ρ cut 0) x) cut) t := by
  induction t generalizing ρ cut with
  | sort => rfl
  | var i =>
    rw [Term.subst, eval_var, splice]
    split
    · rfl
    split
    · exact M.eval_shift _ _ _ _
    · rfl
  | pi _ _ ha hb =>
    rw [Term.subst, eval_pi, eval_pi, ha]
    exact congrArg (M.prod _) (M.abs_congr (fun z => by rw [hb, skip_head, splice_push]))
  | lam _ _ _ hb =>
    rw [Term.subst, eval_lam, eval_lam]
    exact M.abs_congr (fun z => by rw [hb, skip_head, splice_push])
  | app _ _ hf hy => rw [Term.subst, eval_app, eval_app, hf, hy]

theorem eval_subst_zero (b x : Term) (ρ : Nat → D) :
    M.eval ρ (b.subst x 0) = M.eval (push (M.eval ρ x) ρ) b := by
  rw [eval_subst, skip_zero]
  apply congrArg (fun τ => M.eval τ b)
  funext i
  match i with
  | 0 | 1 | _+2 => rfl

theorem eval_beta (a b x : Term) (ρ : Nat → D) :
    M.eval ρ (.app (.lam a b) x) = M.eval ρ (b.subst x 0) := by
  rw [eval_app, eval_lam, app_abs, eval_subst_zero]

theorem eval_red {t r : Term} (red : Red t r) (ρ : Nat → D) : M.eval ρ t = M.eval ρ r := by
  induction red generalizing ρ with
  | refl => rfl
  | trans _ _ h k => exact (h ρ).trans (k ρ)
  | beta => exact M.eval_beta _ _ _ _
  | pi _ _ ha hb =>
    rw [eval_pi, eval_pi, ha]
    exact congrArg (M.prod _) (M.abs_congr (fun x => hb _))
  | lam _ _ _ hb => exact M.abs_congr (fun x => hb _)
  | app _ _ hf hx => rw [eval_app, eval_app, hf, hx]

theorem eval_conv {t r : Term} (eq : Conv t r) (ρ : Nat → D) : M.eval ρ t = M.eval ρ r := by
  induction eq with
  | red h => exact M.eval_red h ρ
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end FormLang.Stage2.TermKernel.Model
