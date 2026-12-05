import FormLang.Sys.Wp

/-!
# Std.Do bridge for branches and loops

`Sys/Wp` handles straight-line code. Here:

* `ifz_of_do`: both arms straight, each arm proved by `mvcgen` on `denote`;
  the result is a `Triple` for the `ifz` with exact cost
  (`brC + scost s` resp. `brC + scost t + brC`).
* `while_of_do`: straight loop body, per-iteration `mvcgen` spec with an
  invariant indexed by remaining iterations; exact cost
  `nsm n (brC + scost body + brC) + brC`.
* `D`: a fuel-indexed, cost-tracking denotation of *all* of `Stmt` (branches
  and loops included) in `StateM (MSt × Cost Res) Bool`. `D_sound`: a `true`
  run is a real `Eval` derivation with exactly the accumulated cost, so
  `Triple.of_D` turns an `mvcgen` proof about `D` into a `Triple`.
-/

set_option linter.deprecated false

namespace FormLang.Sys.WpCtl
open Isa Std.Do FormLang.Sys.Wp

/-! ## Structured rules: branch and loop around straight `mvcgen` blocks -/

theorem ifz_of_do {P : MSt → Prop} {r : Nat} {s t : Stmt} {Q : MSt → Cost Res → Prop}
    (hs0 : Straight s = true) (ht0 : Straight t = true)
    (hs : ⦃fun st => ⌜P st ∧ st.regs r = 0⌝⦄ denote s ⦃⇓ _ st => ⌜Q st (brC + scost s)⌝⦄)
    (ht : ⦃fun st => ⌜P st ∧ st.regs r ≠ 0⌝⦄ denote t ⦃⇓ _ st => ⌜Q st (brC + scost t + brC)⌝⦄) :
    Isa.Triple P (.ifz r s t) Q :=
  Isa.Triple.ifz (Q := Q)
    (Wp.Triple.of_do (Q := fun st c => Q st (brC + c)) hs0 hs)
    (Wp.Triple.of_do (Q := fun st c => Q st (brC + c + brC)) ht0 ht)

theorem while_of_do {r : Nat} {body : Stmt} (hb0 : Straight body = true)
    (I : Nat → MSt → Prop)
    (h0 : ∀ st, I 0 st → st.regs r = 0)
    (hnz : ∀ k st, I (k + 1) st → st.regs r ≠ 0)
    (hb : ∀ k, ⦃fun st => ⌜I (k + 1) st⌝⦄ denote body ⦃⇓ _ st => ⌜I k st⌝⦄) (n : Nat) :
    Isa.Triple (I n) (.whilenz r body)
      (fun st c => c = nsm n (brC + scost body + brC) + brC ∧ I 0 st) :=
  Isa.Triple.whilenz I h0 (fun k =>
    Wp.Triple.of_do (Q := fun st c => c = scost body ∧ I k st) hb0
      (by simpa using hb k)) hnz n

/-! ## General denotation with fuel and cost -/

abbrev σ := MSt × Cost Res

def tick (c : Cost Res) : StateM σ Unit := modify fun p => (p.1, p.2 + c)

/-- Fuel-bounded, cost-tracking meaning of any `Stmt`; `false` = out of fuel
or inline asm. Costs are charged in exactly `Eval`'s order. -/
def D : Nat → Stmt → StateM σ Bool
  | 0, _ => pure false
  | _ + 1, .basic b => do
      modify fun p => (execB b p.1, p.2 + bcost b); pure true
  | f + 1, .seq s t => do
      let ok ← D f s
      if ok then D f t else pure false
  | f + 1, .ifz r s t => do
      let p ← get
      if p.1.regs r = 0 then do tick brC; D f s
      else do
        tick brC
        let ok ← D f t
        tick brC
        pure ok
  | f + 1, .whilenz r s => do
      let p ← get
      if p.1.regs r = 0 then do tick brC; pure true
      else do
        tick brC
        let ok ← D f s
        if ok then do tick brC; D f (.whilenz r s) else pure false
  | _ + 1, .asm _ => pure false

private theorem cadd (a b c : Cost Res) : a + b + c = a + (b + c) := Cost.add_assoc a b c

attribute [local simp] StateT.run bind StateT.bind modify modifyGet MonadStateOf.modifyGet
  StateT.modifyGet get getThe MonadStateOf.get StateT.get pure StateT.pure tick

/-- **Soundness.** A successful run is an `Eval` derivation; the cost counter
grew by exactly the derivation's cost. -/
theorem D_sound : ∀ (f : Nat) (s : Stmt) (m m' : MSt) (c0 c1 : Cost Res),
    (D f s).run (m, c0) = (true, (m', c1)) → ∃ c, c1 = c0 + c ∧ Eval s m m' c := by
  intro f
  induction f with
  | zero => intro s m m' c0 c1 h; simp [D] at h; cases h
  | succ f ih =>
    intro s m m' c0 c1 h
    cases s with
    | basic b =>
      simp [D] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, .basic⟩
    | seq s t =>
      simp [D] at h
      rcases e1 : D f s (m, c0) with ⟨ok, m1, c2⟩
      rw [e1] at h
      cases ok with
      | false => simp at h; cases h
      | true =>
        simp at h
        obtain ⟨ca, rfl, ea⟩ := ih s m m1 c0 c2 e1
        obtain ⟨cb, rfl, eb⟩ := ih t m1 m' _ c1 h
        exact ⟨ca + cb, cadd .., .seq ea eb⟩
    | ifz r s t =>
      by_cases hr : m.regs r = 0
      · simp [D, hr] at h
        obtain ⟨c, rfl, e⟩ := ih s m m' _ c1 h
        exact ⟨_, cadd .., .ifz_z hr e⟩
      · simp [D, hr] at h
        rcases e1 : D f t (m, c0 + brC) with ⟨ok, m1, c2⟩
        rw [e1] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨c, hc, e⟩ := ih t _ _ _ _ e1
        subst hc
        exact ⟨brC + c + brC, by simp only [cadd], .ifz_nz hr e⟩
    | whilenz r s =>
      by_cases hr : m.regs r = 0
      · simp [D, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, .w_z hr⟩
      · simp [D, hr] at h
        rcases e1 : D f s (m, c0 + brC) with ⟨ok, m1, c2⟩
        rw [e1] at h
        cases ok with
        | false => simp at h; cases h
        | true =>
          simp at h
          obtain ⟨ca, rfl, ea⟩ := ih s m m1 _ c2 e1
          obtain ⟨cb, rfl, eb⟩ := ih (.whilenz r s) m1 m' _ c1 h
          exact ⟨brC + ca + brC + cb, by simp only [cadd], .w_nz hr ea eb⟩
    | asm l => simp [D] at h; cases h

/-- **Bridge for arbitrary control flow.** An `mvcgen` proof about `D f s`
started with a zero cost counter gives a `Triple` with the exact cost. -/
theorem Triple.of_D {P : MSt → Prop} {s : Stmt} {Q : MSt → Cost Res → Prop} (f : Nat)
    (h : ⦃fun p => ⌜P p.1 ∧ p.2 = 0⌝⦄ D f s ⦃⇓ ok p => ⌜ok = true ∧ Q p.1 p.2⌝⦄) :
    Isa.Triple P s Q := by
  intro st hp
  have := h (st, 0) ⟨hp, rfl⟩
  simp [wp] at this
  rcases e : D f s (st, 0) with ⟨ok, m', c1⟩
  simp only [e, Id.run] at this
  obtain ⟨rfl, hq⟩ := this
  obtain ⟨c, rfl, ev⟩ := D_sound f s st m' 0 c1 e
  rw [Cost.zero_add] at hq
  exact ⟨m', c, ev, hq⟩

/-! ## Examples -/

/-- `if r0 = 0 then r2 := r1 else r2 := r0` (i.e. `r0` or default `r1`). -/
def orDefault : Stmt := .ifz 0 (.basic (.add 2 1 3)) (.basic (.add 2 0 3))

theorem orDefault_spec (a d : Nat) :
    Isa.Triple (fun st => st.regs 0 = a ∧ st.regs 1 = d ∧ st.regs 3 = 0) orDefault
      (fun st c => st.regs 2 = (if a = 0 then d else a) ∧
        c = (if a = 0 then brC + mk 1 0 0 0 else brC + mk 1 0 0 0 + brC)) :=
  ifz_of_do rfl rfl
    (by
      simp only [denote_basic]; mvcgen
      rename_i st hp _
      obtain ⟨⟨rfl, rfl, h3⟩, hz⟩ := hp
      simp (config := {zetaDelta := true}) [execB, upd, hz, h3, scost, bcost])
    (by
      simp only [denote_basic]; mvcgen
      rename_i st hp _
      obtain ⟨⟨rfl, rfl, h3⟩, hz⟩ := hp
      simp (config := {zetaDelta := true}) [execB, upd, hz, h3, scost, bcost])

/-- Same branch, proved in one shot by `mvcgen` on the general denotation. -/
theorem orDefault_D (a d : Nat) :
    Isa.Triple (fun st => st.regs 0 = a ∧ st.regs 1 = d ∧ st.regs 3 = 0) orDefault
      (fun st _ => st.regs 2 = (if a = 0 then d else a)) :=
  Triple.of_D 2 (by
    unfold orDefault
    simp only [D, tick]
    mvcgen
    all_goals simp_all (config := {zetaDelta := true}) [execB, upd])

/-- Loop: `while r0 ≠ 0 { r0 := r0 - r1; r2 := r2 + r3 }` with `r1 = 1`:
`r2 += n * b`. -/
def mulAcc : Stmt := .whilenz 0 (.seq (.basic (.sub 0 0 1)) (.basic (.add 2 2 3)))

def mulInv (a b n : Nat) (k : Nat) (st : MSt) : Prop :=
  st.regs 0 = k ∧ st.regs 1 = 1 ∧ st.regs 3 = b ∧ st.regs 2 + k * b = a + n * b

theorem mulAcc_spec (a b n : Nat) :
    Isa.Triple (mulInv a b n n) mulAcc
      (fun st c => st.regs 2 = a + n * b ∧
        c = nsm n (brC + mk 2 0 0 0 + brC) + brC) := by
  have h := while_of_do (r := 0) (body := .seq (.basic (.sub 0 0 1)) (.basic (.add 2 2 3))) rfl
    (mulInv a b n) (fun st h => h.1) (fun k st h => by rw [h.1]; omega)
    (fun k => by
      simp only [denote_basic, denote_seq]
      mvcgen
      rename_i st hI _ _
      obtain ⟨h0, h1, h3, h2⟩ := hI
      simp (config := {zetaDelta := true}) only [mulInv, execB, upd]
      simp [h0, h1, h3]
      rw [Nat.add_mul] at h2; omega) n
  refine Isa.Triple.conseq (fun _ h => h) h ?_
  rintro st c ⟨hc, h0, -, -, h2⟩
  refine ⟨by simpa using h2, ?_⟩
  rw [hc]; congr 3; decide

end FormLang.Sys.WpCtl
