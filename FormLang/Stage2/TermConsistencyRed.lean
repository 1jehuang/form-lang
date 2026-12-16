import FormLang.Stage2.TermConsistencySubst

/-!
# Confluence of the kernel's beta reduction

Parallel reduction contracts any selection of the redexes in a term.
Every such step can be completed to the same full development. Its
transitive closure coincides with `Red`, so even an arbitrary zigzag of
conversions has a common reduct. This does not assume normalization,
well-scoping, typing, or correctness of the fuel-bounded rewriter.
-/
namespace FormLang.Stage2.TermKernel

theorem Term.shift_contract (b x : Term) (n cut : Nat) :
    (b.subst x 0).shift n cut = (b.shift n (cut+1)).subst (x.shift n cut) 0 :=
  b.subst_shift_high x n cut 0

theorem Term.subst_contract (b x y : Term) (cut : Nat) :
    (b.subst x 0).subst y cut = (b.subst y (cut+1)).subst (x.subst y cut) 0 :=
  b.subst_subst x y cut 0

private inductive Par : Term → Term → Prop where
  | sort {u} : Par (.sort u) (.sort u)
  | var {i} : Par (.var i) (.var i)
  | pi {a b c d} : Par a c → Par b d → Par (.pi a b) (.pi c d)
  | lam {a b c d} : Par a c → Par b d → Par (.lam a b) (.lam c d)
  | app {f x g y} : Par f g → Par x y → Par (.app f x) (.app g y)
  | beta {a b x d y} : Par b d → Par x y → Par (.app (.lam a b) x) (d.subst y 0)

variable {t r s x y a b c d : Term}

private theorem Par.refl (t : Term) : Par t t := by
  induction t with
  | sort => exact .sort
  | var => exact .var
  | pi _ _ ha hb => exact .pi ha hb
  | lam _ _ ha hb => exact .lam ha hb
  | app _ _ hf hx => exact .app hf hx

private theorem Par.red (p : Par t r) : Red t r := by
  induction p with
  | sort | var => exact .refl
  | pi _ _ ha hb => exact .pi ha hb
  | lam _ _ ha hb => exact .lam ha hb
  | app _ _ hf hx => exact .app hf hx
  | beta _ _ hb hx => exact .trans (.app (.lam .refl hb) hx) .beta

private theorem Par.shift (p : Par t r) (n cut : Nat) :
    Par (t.shift n cut) (r.shift n cut) := by
  induction p generalizing cut with
  | sort => exact .sort
  | var => exact .var
  | pi _ _ ha hb => exact .pi (ha cut) (hb (cut+1))
  | lam _ _ ha hb => exact .lam (ha cut) (hb (cut+1))
  | app _ _ hf hx => exact .app (hf cut) (hx cut)
  | beta _ _ hb hx =>
    rw [Term.shift_contract]
    exact .beta (hb (cut+1)) (hx cut)

private theorem Par.subst (p : Par t r) (q : Par x y) (cut : Nat) :
    Par (t.subst x cut) (r.subst y cut) := by
  induction p generalizing cut with
  | sort => exact .sort
  | var =>
    simp only [Term.subst]
    split
    · exact .var
    split
    · exact q.shift cut 0
    · exact .var
  | pi _ _ ha hb => exact .pi (ha cut) (hb (cut+1))
  | lam _ _ ha hb => exact .lam (ha cut) (hb (cut+1))
  | app _ _ hf hx => exact .app (hf cut) (hx cut)
  | beta _ _ hb hx =>
    rw [Term.subst_contract]
    exact .beta (hb (cut+1)) (hx cut)

/-- Contract the original redexes, not new ones exposed by contracting
inside a function position. -/
private def develop : Term → Term
  | .sort u => .sort u
  | .var i => .var i
  | .pi a b => .pi (develop a) (develop b)
  | .lam a b => .lam (develop a) (develop b)
  | .app (.lam _ b) x => (develop b).subst (develop x) 0
  | .app f x => .app (develop f) (develop x)

private theorem Par.complete (p : Par t r) : Par r (develop t) := by
  induction p with
  | sort => exact .sort
  | var => exact .var
  | pi _ _ ha hb => exact .pi ha hb
  | lam _ _ ha hb => exact .lam ha hb
  | beta _ _ hb hx => exact hb.subst hx 0
  | @app f x g y p _ hf hx =>
    cases f with
    | lam a b =>
      cases p with
      | lam _ _ =>
        cases hf with
        | lam _ hb => exact .beta hb hx
    | sort | var | pi | app => exact .app hf hx

/-- Nonempty paths suffice because parallel reduction is reflexive. -/
private inductive Path : Term → Term → Prop where
  | step {t r : Term} : Par t r → Path t r
  | trans {t r s : Term} : Path t r → Path r s → Path t s

private theorem Path.red (p : Path t r) : Red t r := by
  induction p with
  | step h => exact h.red
  | trans _ _ h k => exact h.trans k

private theorem Path.map (p : Path t r) (f : Term → Term)
    (compat : ∀ {a b}, Par a b → Par (f a) (f b)) : Path (f t) (f r) := by
  induction p with
  | step h => exact .step (compat h)
  | trans _ _ h k => exact h.trans k

private theorem Path.map₂ (p : Path t r) (q : Path x y) (f : Term → Term → Term)
    (compat : ∀ {a b c d}, Par a c → Par b d → Par (f a b) (f c d)) :
    Path (f t x) (f r y) :=
  .trans (p.map (f · x) (fun h => compat h (.refl _)))
    (q.map (f r) (fun h => compat (.refl _) h))

private theorem Red.path (h : Red t r) : Path t r := by
  induction h with
  | refl => exact .step (.refl _)
  | trans _ _ h k => exact h.trans k
  | beta => exact .step (.beta (.refl _) (.refl _))
  | pi _ _ ha hb => exact ha.map₂ hb .pi .pi
  | lam _ _ ha hb => exact ha.map₂ hb .lam .lam
  | app _ _ hf hx => exact hf.map₂ hx .app .app

private theorem Path.strip (p : Path t r) (q : Par t s) : ∃ u, Par r u ∧ Path s u := by
  induction p generalizing s with
  | step h => exact ⟨_, h.complete, .step q.complete⟩
  | trans _ _ ih ik =>
    obtain ⟨_, h, k⟩ := ih q
    obtain ⟨_, m, n⟩ := ik h
    exact ⟨_, m, k.trans n⟩

private theorem Path.join (p : Path t r) (q : Path t s) : ∃ u, Path r u ∧ Path s u := by
  induction q generalizing r with
  | step h =>
    obtain ⟨_, h, k⟩ := p.strip h
    exact ⟨_, .step h, k⟩
  | trans _ _ ih ik =>
    obtain ⟨_, h, k⟩ := ih p
    obtain ⟨_, m, n⟩ := ik k
    exact ⟨_, h.trans m, n⟩

theorem Red.confluent (h : Red t r) (k : Red t s) : ∃ u, Red r u ∧ Red s u := by
  obtain ⟨_, p, q⟩ := h.path.join k.path
  exact ⟨_, p.red, q.red⟩

/-- Church-Rosser for the exact conversion used by `Typing.convert`. -/
theorem Conv.join (h : Conv t r) : ∃ u, Red t u ∧ Red r u := by
  induction h with
  | red h => exact ⟨_, h, .refl⟩
  | symm _ ih =>
    obtain ⟨_, p, q⟩ := ih
    exact ⟨_, q, p⟩
  | trans _ _ ih ik =>
    obtain ⟨_, p, q⟩ := ih
    obtain ⟨_, m, n⟩ := ik
    obtain ⟨_, h, k⟩ := q.confluent m
    exact ⟨_, p.trans h, n.trans k⟩

theorem Red.shift (h : Red t r) (n cut : Nat) : Red (t.shift n cut) (r.shift n cut) :=
  (h.path.map (·.shift n cut) (fun p => p.shift n cut)).red

theorem Red.subst (h : Red t r) (k : Red x y) (cut : Nat) :
    Red (t.subst x cut) (r.subst y cut) :=
  (h.path.map₂ k.path (fun b z => b.subst z cut) (fun p q => p.subst q cut)).red

theorem Conv.refl : Conv t t := .red .refl

theorem Conv.shift (h : Conv t r) (n cut : Nat) : Conv (t.shift n cut) (r.shift n cut) := by
  obtain ⟨_, p, q⟩ := h.join
  exact .trans (.red (p.shift n cut)) (.symm (.red (q.shift n cut)))

theorem Conv.subst (h : Conv t r) (k : Conv x y) (cut : Nat) :
    Conv (t.subst x cut) (r.subst y cut) := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, m, n⟩ := k.join
  exact .trans (.red (p.subst m cut)) (.symm (.red (q.subst n cut)))

/-! ## Conversion of normal forms and of product heads -/

theorem Red.eq_of_normal (h : Red t r) (normal : t.Normal) : t = r := by
  induction h with
  | refl => rfl
  | trans _ _ ih ik =>
    cases ih normal
    exact ik normal
  | beta => exact False.elim normal.2.2
  | pi _ _ ha hb | lam _ _ ha hb => rw [ha normal.1, hb normal.2]
  | app _ _ hf hx => rw [hf normal.1, hx normal.2.1]

theorem Conv.to_normal (h : Conv t r) (normal : r.Normal) : Red t r := by
  obtain ⟨_, p, q⟩ := h.join
  cases q.eq_of_normal normal
  exact p

theorem Conv.eq_of_normal (h : Conv t r) (nt : t.Normal) (nr : r.Normal) : t = r :=
  (h.to_normal nr).eq_of_normal nt

theorem Red.pi_inv (h : Red (.pi a b) r) :
    ∃ c d, r = .pi c d ∧ Red a c ∧ Red b d := by
  generalize eq : Term.pi a b = t at h
  induction h generalizing a b with
  | refl => exact ⟨_, _, eq.symm, .refl, .refl⟩
  | trans _ _ ih ik =>
    obtain ⟨_, _, e, ha, hb⟩ := ih eq
    obtain ⟨_, _, f, hc, hd⟩ := ik e.symm
    exact ⟨_, _, f, ha.trans hc, hb.trans hd⟩
  | pi ha hb => cases eq; exact ⟨_, _, rfl, ha, hb⟩
  | lam | app | beta => contradiction

/-- Product compatibility for arbitrary, possibly open and non-normal,
types. The intermediate conversions need not themselves be typed. -/
theorem Conv.pi_inj (h : Conv (.pi a b) (.pi c d)) : Conv a c ∧ Conv b d := by
  obtain ⟨_, p, q⟩ := h.join
  obtain ⟨_, _, rfl, ha, hb⟩ := p.pi_inv
  obtain ⟨_, _, e, hc, hd⟩ := q.pi_inv
  cases e
  exact ⟨.trans (.red ha) (.symm (.red hc)), .trans (.red hb) (.symm (.red hd))⟩

theorem Conv.sort_not_pi {u : Nat} (h : Conv (.sort u) (.pi a b)) : False := by
  obtain ⟨_, _, e, _⟩ := (h.symm.to_normal trivial).pi_inv
  contradiction

theorem Conv.var_not_pi {i : Nat} (h : Conv (.var i) (.pi a b)) : False := by
  obtain ⟨_, _, e, _⟩ := (h.symm.to_normal trivial).pi_inv
  contradiction

end FormLang.Stage2.TermKernel
