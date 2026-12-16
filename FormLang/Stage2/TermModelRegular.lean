import FormLang.Stage2.TermConsistencyTyping

/-!
# Recovering sorted product premises: structural lemmas

The kernel's `Typing.lam` does not ask separately for formation of its
codomain, and `Typing.app` does not ask for formation of the product. A
semantic proof cannot silently invoke a sorted product law in those cases.

`Model.Regular` is an intermediate derivation recording both premises at
each use of a product. It allows raw application results and conversion to
a formed type, but no witness reduction rule. Here we prove substitution
and type correctness. `TermModelFormation` proves preservation and derives
these annotated derivations from the actual rules. This is not a second
checker, and no annotated derivation is required from the caller.
-/
namespace FormLang.Stage2.TermKernel.Model

inductive Regular : List Term → Term → Term → Prop where
  | sort {Γ i} : Regular Γ (.sort i) (.sort (i+1))
  | var {Γ i a} : Binding Γ i a → Regular Γ (.var i) a
  | pi {Γ a b i j} : Regular Γ a (.sort i) → Regular (a :: Γ) b (.sort j) →
      Regular Γ (.pi a b) (.sort (piLevel i j))
  | lam {Γ a b t i j} : Regular Γ a (.sort i) → Regular (a :: Γ) b (.sort j) →
      Regular (a :: Γ) t b → Regular Γ (.lam a t) (.pi a b)
  | app {Γ a b f x i j} : Regular Γ a (.sort i) → Regular (a :: Γ) b (.sort j) →
      Regular Γ f (.pi a b) → Regular Γ x a → Regular Γ (.app f x) (b.subst x 0)
  | convert {Γ t a b i} : Regular Γ t a → Regular Γ b (.sort i) → Conv a b → Regular Γ t b

namespace Regular

variable {Γ Δ : List Term} {t x a b c : Term} {i n cut : Nat}

private theorem raise_var (p : Binding Γ i a) : (Term.var i).shift 1 0 = .var (i+1) := by
  cases p <;> rfl

/-! ## Weakening and changing the type of a binder -/

private def Lifts (Γ Δ : List Term) (n cut : Nat) : Prop :=
  ∀ {i a}, Binding Γ i a → Binding Δ (if i ≤ cut then i else i+n) (a.shift n cut)

private theorem Lifts.cons (ok : Lifts Γ Δ n cut) (a : Term) :
    Lifts (a :: Γ) (a.shift n cut :: Δ) n (cut+1) := by
  intro i b p
  cases p with
  | here =>
    rw [ite_eq_left (by omega : 1 ≤ cut+1), ← Term.shift_comm a n 1 (Nat.zero_le cut)]
    exact .here
  | @there _ j b _ q =>
    have eq : (if j+1 ≤ cut+1 then j+1 else j+1+n) =
        (if j ≤ cut then j else j+n)+1 := by split <;> split <;> omega
    rw [eq, ← Term.shift_comm b n 1 (Nat.zero_le cut)]
    exact .there (ok q)

private theorem lift (h : Regular Γ t a) (ok : Lifts Γ Δ n cut) :
    Regular Δ (t.shift n cut) (a.shift n cut) := by
  induction h generalizing Δ cut with
  | sort => exact .sort
  | var p => exact .var (ok p)
  | pi _ _ ha hb => exact .pi (ha ok) (hb (ok.cons _))
  | lam _ _ _ ha hb ht => exact .lam (ha ok) (hb (ok.cons _)) (ht (ok.cons _))
  | app _ _ _ _ ha hb hf hx =>
    rw [Term.shift_contract]
    exact .app (ha ok) (hb (ok.cons _)) (hf ok) (hx ok)
  | convert _ _ eq ht hb => exact .convert (ht ok) (hb ok) (eq.shift n cut)

theorem weaken (h : Regular Γ t b) (a : Term) :
    Regular (a :: Γ) (t.shift 1 0) (b.shift 1 0) := by
  apply h.lift
  intro i c p
  have pos : 0 < i := by cases p <;> exact Nat.succ_pos _
  rw [ite_eq_right (Nat.not_le_of_gt pos)]
  exact .there p

private def Rebinds (Γ Δ : List Term) : Prop :=
  ∀ {i a}, Binding Γ i a → Regular Δ (.var i) a

private theorem Rebinds.cons (ok : Rebinds Γ Δ) (a : Term) : Rebinds (a :: Γ) (a :: Δ) := by
  intro i b p
  cases p with
  | here => exact .var .here
  | there q => simpa only [raise_var q] using (ok q).weaken a

private theorem rebind (h : Regular Γ t a) (ok : Rebinds Γ Δ) : Regular Δ t a := by
  induction h generalizing Δ with
  | sort => exact .sort
  | var p => exact ok p
  | pi _ _ ha hb => exact .pi (ha ok) (hb (ok.cons _))
  | lam _ _ _ ha hb ht => exact .lam (ha ok) (hb (ok.cons _)) (ht (ok.cons _))
  | app _ _ _ _ ha hb hf hx => exact .app (ha ok) (hb (ok.cons _)) (hf ok) (hx ok)
  | convert _ _ eq ht hb => exact .convert (ht ok) (hb ok) eq

theorem closed (h : Regular [] t a) : Regular Γ t a := h.rebind (by intro i b p; cases p)

theorem changeDomain (h : Regular (a :: Γ) t b) (dom : Regular Γ a (.sort i))
    (eq : Conv a c) : Regular (c :: Γ) t b := by
  apply h.rebind
  intro i d p
  cases p with
  | here => exact .convert (.var .here) (dom.weaken c) (eq.symm.shift 1 0)
  | there q => exact .var (.there q)

/-! ## Substitution and type correctness -/

private def Replaces (Γ Δ : List Term) (x : Term) (cut : Nat) : Prop :=
  ∀ {i a}, Binding Γ i a → Regular Δ ((Term.var i).subst x cut) (a.subst x cut)

private theorem Replaces.cons (ok : Replaces Γ Δ x cut) (a : Term) :
    Replaces (a :: Γ) (a.subst x cut :: Δ) x (cut+1) := by
  intro i b p
  cases p with
  | here =>
    rw [Term.subst, ite_eq_left (by omega : 1 ≤ cut+1),
      ← Term.subst_shift_low a x 1 (Nat.zero_le cut)]
    exact .var .here
  | there q =>
    simpa only [Term.subst_shift_low _ x 1 (Nat.zero_le cut), raise_var q] using
      (ok q).weaken (a.subst x cut)

private theorem replace (h : Regular Γ t a) (ok : Replaces Γ Δ x cut) :
    Regular Δ (t.subst x cut) (a.subst x cut) := by
  induction h generalizing Δ cut with
  | sort => exact .sort
  | var p => exact ok p
  | pi _ _ ha hb => exact .pi (ha ok) (hb (ok.cons _))
  | lam _ _ _ ha hb ht => exact .lam (ha ok) (hb (ok.cons _)) (ht (ok.cons _))
  | app _ _ _ _ ha hb hf hx =>
    rw [Term.subst_contract]
    exact .app (ha ok) (hb (ok.cons _)) (hf ok) (hx ok)
  | convert _ _ eq ht hb => exact .convert (ht ok) (hb ok) (eq.subst .refl cut)

theorem subst (body : Regular (a :: Γ) t b) (arg : Regular Γ x a) :
    Regular Γ (t.subst x 0) (b.subst x 0) := by
  apply body.replace
  intro i c p
  cases p with
  | here =>
    rw [Term.shift_subst_cancel]
    simpa [Term.subst] using arg
  | there q =>
    rw [← raise_var q, Term.shift_subst_cancel, Term.shift_subst_cancel]
    exact .var q

/-- Formation of every lookup, with its type expressed in the full context. -/
def Context (Γ : List Term) : Prop :=
  ∀ {i a}, Binding Γ i a → ∃ u, Regular Γ a (.sort u)

theorem Context.empty : Context [] := by intro i a p; cases p

theorem Context.cons (ok : Context Γ) (dom : Regular Γ a (.sort i)) : Context (a :: Γ) := by
  intro j b p
  cases p with
  | here => exact ⟨_, dom.weaken a⟩
  | there q =>
    obtain ⟨_, formed⟩ := ok q
    exact ⟨_, formed.weaken a⟩

theorem formation (h : Regular Γ t a) (ok : Context Γ) : ∃ u, Regular Γ a (.sort u) := by
  cases h with
  | sort => exact ⟨_, .sort⟩
  | var p => exact ok p
  | pi => exact ⟨_, .sort⟩
  | lam dom cod _ => exact ⟨_, .pi dom cod⟩
  | app _ cod _ arg => exact ⟨_, cod.subst arg⟩
  | convert _ hb _ => exact ⟨_, hb⟩

end Regular
end FormLang.Stage2.TermKernel.Model
