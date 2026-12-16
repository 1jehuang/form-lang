import FormLang.Stage2.TermConsistencyRed

/-!
# Inversion through witness reduction

`Typing` includes a rule that can reduce the witness, so a derivation of
a lambda need not end in `Typing.lam`. Here we derive a syntax-directed
necessary condition `CoreTyping` instead. It keeps dependent domains,
argument types and the actual universe rules, but allows conversion of a
result type without rechecking formation and does not require the result of
an application to be normal. There is no rule reducing a witness in this
judgment. Preservation under `Red` is proved, not assumed.

Only the direction `Typing.core` is needed. In particular the relaxed
judgment is not used to certify terms for the checker.
-/
namespace FormLang.Stage2.TermKernel

/-- One-based lookup with the type expressed in the *full* context. -/
inductive Binding : List Term → Nat → Term → Prop where
  | here {a Γ} : Binding (a :: Γ) 1 (a.shift 1 0)
  | there {Γ i a b} : Binding Γ i a → Binding (b :: Γ) (i+1) (a.shift 1 0)

inductive CoreTyping : List Term → Term → Term → Prop where
  | sort {Γ u c} : Conv (.sort (u+1)) c → CoreTyping Γ (.sort u) c
  | var {Γ i a c} : Binding Γ i a → Conv a c → CoreTyping Γ (.var i) c
  | pi {Γ a b u v c} : CoreTyping Γ a (.sort u) → CoreTyping (a :: Γ) b (.sort v) →
      Conv (.sort (piLevel u v)) c → CoreTyping Γ (.pi a b) c
  | lam {Γ a b t u c} : CoreTyping Γ a (.sort u) → CoreTyping (a :: Γ) t b →
      Conv (.pi a b) c → CoreTyping Γ (.lam a t) c
  | app {Γ a b f x c} : CoreTyping Γ f (.pi a b) → CoreTyping Γ x a →
      Conv (b.subst x 0) c → CoreTyping Γ (.app f x) c

variable {Γ Δ : List Term} {t r x a b c : Term} {i n cut : Nat}

theorem Binding.lookup (hit : Γ[i]? = some a) : Binding Γ (i+1) (a.shift (i+1) 0) := by
  induction Γ generalizing i with
  | nil => contradiction
  | cons b Γ ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact .here
    | succ i =>
      have up := Binding.there (b := b) (ih (i := i) hit)
      rw [Term.shift_fuse _ _ _ (Nat.le_refl 0) (Nat.zero_le _)] at up
      exact up

private theorem Binding.raise (h : Binding Γ i a) : (Term.var i).shift 1 0 = .var (i+1) := by
  cases h <;> rfl

theorem CoreTyping.convert (h : CoreTyping Γ t a) (k : Conv a b) : CoreTyping Γ t b := by
  cases h with
  | sort eq => exact .sort (eq.trans k)
  | var p eq => exact .var p (eq.trans k)
  | pi ha hb eq => exact .pi ha hb (eq.trans k)
  | lam ha ht eq => exact .lam ha ht (eq.trans k)
  | app hf hx eq => exact .app hf hx (eq.trans k)

/-! ## Weakening and context conversion -/

/-- A shift is admissible if it transports each lookup to a lookup with
the shifted type, up to conversion. The zero shift covers context conversion. -/
private def Lifts (Γ Δ : List Term) (n cut : Nat) : Prop :=
  ∀ {i a}, Binding Γ i a →
    ∃ b, Binding Δ (if i ≤ cut then i else i+n) b ∧ Conv b (a.shift n cut)

private theorem Lifts.cons (ok : Lifts Γ Δ n cut) (a : Term) :
    Lifts (a :: Γ) (a.shift n cut :: Δ) n (cut+1) := by
  intro i b p
  cases p with
  | here =>
    rw [ite_eq_left (by omega : 1 ≤ cut+1), ← Term.shift_comm a n 1 (Nat.zero_le cut)]
    exact ⟨_, .here, .refl⟩
  | @there _ j b _ q =>
    obtain ⟨_, p, eq⟩ := ok q
    have index : (if j+1 ≤ cut+1 then j+1 else j+1+n) =
        (if j ≤ cut then j else j+n)+1 := by split <;> split <;> omega
    rw [index, ← Term.shift_comm b n 1 (Nat.zero_le cut)]
    exact ⟨_, .there p, eq.shift 1 0⟩

private theorem CoreTyping.lift (h : CoreTyping Γ t a) (ok : Lifts Γ Δ n cut) :
    CoreTyping Δ (t.shift n cut) (a.shift n cut) := by
  induction h generalizing Δ cut with
  | sort eq => exact .sort (eq.shift n cut)
  | var p eq =>
    obtain ⟨_, q, k⟩ := ok p
    exact .var q (k.trans (eq.shift n cut))
  | pi _ _ eq ha hb => exact .pi (ha ok) (hb (ok.cons _)) (eq.shift n cut)
  | lam _ _ eq ha ht => exact .lam (ha ok) (ht (ok.cons _)) (eq.shift n cut)
  | app _ _ eq hf hx =>
    have k := eq.shift n cut
    rw [Term.shift_contract] at k
    exact .app (hf ok) (hx ok) k

theorem CoreTyping.weaken (h : CoreTyping Γ t b) (a : Term) :
    CoreTyping (a :: Γ) (t.shift 1 0) (b.shift 1 0) := by
  apply h.lift
  intro i c p
  have pos : 0 < i := by cases p <;> exact Nat.succ_pos _
  rw [ite_eq_right (Nat.not_le_of_gt pos)]
  exact ⟨_, .there p, .refl⟩

private theorem CoreTyping.recontext (h : CoreTyping Γ t a)
    (ok : ∀ {i b}, Binding Γ i b → ∃ c, Binding Δ i c ∧ Conv c b) : CoreTyping Δ t a := by
  have lifts : Lifts Γ Δ 0 0 := by
    intro i b p
    simpa using ok p
  simpa using h.lift lifts

theorem CoreTyping.changeDomain (h : CoreTyping (a :: Γ) t b) (eq : Conv a c) :
    CoreTyping (c :: Γ) t b := by
  apply h.recontext
  intro i d p
  cases p with
  | here => exact ⟨_, .here, eq.symm.shift 1 0⟩
  | there q => exact ⟨_, .there q, .refl⟩

/-! ## Typed substitution -/

private def Replaces (Γ Δ : List Term) (x : Term) (cut : Nat) : Prop :=
  ∀ {i a}, Binding Γ i a → CoreTyping Δ ((Term.var i).subst x cut) (a.subst x cut)

private theorem Replaces.cons (ok : Replaces Γ Δ x cut) (a : Term) :
    Replaces (a :: Γ) (a.subst x cut :: Δ) x (cut+1) := by
  intro i b p
  cases p with
  | here =>
    rw [Term.subst, ite_eq_left (by omega : 1 ≤ cut+1),
      ← Term.subst_shift_low a x 1 (Nat.zero_le cut)]
    exact .var .here .refl
  | there q =>
    simpa only [Term.subst_shift_low _ x 1 (Nat.zero_le cut), q.raise] using
      (ok q).weaken (a.subst x cut)

private theorem CoreTyping.replace (h : CoreTyping Γ t a) (ok : Replaces Γ Δ x cut) :
    CoreTyping Δ (t.subst x cut) (a.subst x cut) := by
  induction h generalizing Δ cut with
  | sort eq => exact .sort (eq.subst (.refl (t := x)) cut)
  | var p eq => exact (ok p).convert (eq.subst .refl cut)
  | pi _ _ eq ha hb => exact .pi (ha ok) (hb (ok.cons _)) (eq.subst .refl cut)
  | lam _ _ eq ha ht => exact .lam (ha ok) (ht (ok.cons _)) (eq.subst .refl cut)
  | app _ _ eq hf hx =>
    have k := eq.subst (.refl (t := x)) cut
    rw [Term.subst_contract] at k
    exact .app (hf ok) (hx ok) k

/-- Substitute in the witness and its dependent type simultaneously. -/
theorem CoreTyping.subst (body : CoreTyping (a :: Γ) t b) (arg : CoreTyping Γ x a) :
    CoreTyping Γ (t.subst x 0) (b.subst x 0) := by
  apply body.replace
  intro i c p
  cases p with
  | here =>
    rw [Term.shift_subst_cancel]
    simpa [Term.subst] using arg
  | there q =>
    rw [← q.raise, Term.shift_subst_cancel, Term.shift_subst_cancel]
    exact .var q .refl

/-! ## Admissibility of witness reduction -/

/-- Preservation for all open terms. In the beta case, product
compatibility first recovers the actual domain of the lambda and the
conversion needed on the substituted codomain. -/
theorem CoreTyping.reduce (h : CoreTyping Γ t a) (red : Red t r) : CoreTyping Γ r a := by
  induction red generalizing Γ a with
  | refl => exact h
  | trans _ _ ih ik => exact ik (ih h)
  | beta =>
    cases h with
    | app fn arg result =>
      cases fn with
      | lam _ body eq =>
        obtain ⟨dom, cod⟩ := eq.pi_inj
        exact (body.subst (arg.convert dom.symm)).convert ((cod.subst .refl 0).trans result)
  | pi dom _ ih ik =>
    cases h with
    | pi ha hb eq => exact .pi (ih ha) ((ik hb).changeDomain (.red dom)) eq
  | lam dom _ ih ik =>
    cases h with
    | lam ha ht eq =>
      exact .lam (ih ha) ((ik ht).changeDomain (.red dom))
        (.trans (.symm (.red (.pi dom .refl))) eq)
  | app _ arg ih ik =>
    cases h with
    | app hf hx eq =>
      exact .app (ih hf) (ik hx) (.trans (.symm (.red (Red.subst .refl arg 0))) eq)

/-- Every derivation in the shipped presentation admits syntax-directed
inversion, including uses of closed weakening, application normalization,
witness reduction and symmetric type conversion. -/
theorem Typing.core (h : Typing Γ t a) : CoreTyping Γ t a := by
  induction h with
  | sort => exact .sort .refl
  | var hit => exact .var (.lookup hit) .refl
  | closed _ ih => exact ih.recontext (by intro i b p; cases p)
  | pi _ _ ha hb => exact .pi ha hb .refl
  | lam _ _ ha ht => exact .lam ha ht .refl
  | app _ _ red _ hf hx => exact .app hf hx (.red red)
  | reduce _ red ih => exact ih.reduce red
  | convert _ _ eq ih _ => exact ih.convert eq

end FormLang.Stage2.TermKernel
