import FormLang.Design

/-!
# Backward simulation: the machine never does anything the source does not

`compile_correct` shows every source run is a machine run. Here we prove the
converse: every machine run of the compiled image that reaches its end comes
from a source run with the same final state and cost (`compile_complete`).
Hence a source program that diverges never halts on the machine
(`diverge_preserved`), and source and machine behaviours coincide exactly
(`compile_iff`).

Inline `asm` blocks must be well formed: every jump stays inside the block or
lands exactly on its end (`AsmWF`). Everything the compiler emits is.
-/

set_option linter.deprecated false


namespace FormLang.Isa

abbrev L (s : Stmt) : Int := ((compile s).length : Int)

set_option hygiene false in
macro "lenomega" : tactic => `(tactic| (simp only [L, compile, List.length_append, List.length_singleton] at *; push_cast at *; omega))

theorem fetch_eq_of {C : List Instr} {p q : Int} {i j : Instr} (h : fetch C p = some i)
    (hq : p = q) (hf : fetch C q = some j) : j = i := by
  subst hq; rw [h] at hf; cases hf; rfl

/-- Step-counted runs. -/
inductive StepsN (C : List Instr) : Nat → Int → MSt → Int → MSt → Cost Res → Prop where
  | refl {pc s} : StepsN C 0 pc s pc s 0
  | step {n pc s i pc' s' c pc'' s'' c'} :
      fetch C pc = some i → stepI i pc s = (pc', s', c) →
      StepsN C n pc' s' pc'' s'' c' → StepsN C (n + 1) pc s pc'' s'' (c + c')

namespace StepsN
variable {C : List Instr}

theorem toSteps {n : Nat} {a b : Int} {s s' : MSt} {c : Cost Res} (h : StepsN C n a s b s' c) :
    Steps C a s b s' c := by
  induction h with
  | refl => exact .refl
  | step hf hs _ ih => exact .step hf hs ih

theorem ofSteps {a b : Int} {s s' : MSt} {c : Cost Res} (h : Steps C a s b s' c) :
    ∃ n, StepsN C n a s b s' c := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | step hf hs _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, .step hf hs h⟩

theorem inv {n : Nat} {a e : Int} {s s' : MSt} {c : Cost Res} (h : StepsN C n a s e s' c)
    (hne : a ≠ e) : ∃ n' i pc' s1 c0 c', n = n' + 1 ∧ fetch C a = some i ∧
      stepI i a s = (pc', s1, c0) ∧ StepsN C n' pc' s1 e s' c' ∧ c = c0 + c' := by
  cases h with
  | refl => exact absurd rfl hne
  | step hf hs h' => exact ⟨_, _, _, _, _, _, rfl, hf, hs, h', rfl⟩

theorem cast {n : Nat} {a a' b : Int} {s s' : MSt} {c : Cost Res} (h : StepsN C n a s b s' c)
    (ha : a = a') : StepsN C n a' s b s' c := ha ▸ h

/-- At a pc with no instruction, a run must be empty. -/
theorem at_end {n : Nat} {a : Int} {s s' : MSt} {c : Cost Res} (hend : fetch C a = none)
    (h : StepsN C n a s a s' c) : s' = s ∧ c = 0 := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hf _ _ => rw [hend] at hf; cases hf

end StepsN

/-- Jumps of an asm block stay within `[0, length]`. -/
def BlockWF (D : List Instr) : Prop :=
  ∀ k i s, fetch D k = some i → 0 ≤ (stepI i k s).1 ∧ (stepI i k s).1 ≤ D.length

def AsmWF : Stmt → Prop
  | .basic _ => True
  | .seq s t => AsmWF s ∧ AsmWF t
  | .ifz _ s t => AsmWF s ∧ AsmWF t
  | .whilenz _ s => AsmWF s
  | .asm D => BlockWF D

theorem fetch_inside {C D : List Instr} {pos k : Int} (hc : CodeAt C pos D) (h0 : 0 ≤ k)
    (hk : k < D.length) : ∃ i, fetch D k = some i ∧ fetch C (pos + k) = some i := by
  have : fetch D k = some D[k.toNat] := by
    unfold fetch; rw [if_pos h0]; exact List.getElem?_eq_getElem (by omega)
  exact ⟨_, this, hc.fetch this⟩

/-- A run entering a well-formed block and ending outside it passes through the
block's end, after a run of the block itself. -/
theorem block_exit {C D : List Instr} {pos : Int} (hc : CodeAt C pos D) (hwf : BlockWF D) :
    ∀ (n : Nat) (k : Int) st e st' c, 0 ≤ k → k ≤ D.length → (e < pos ∨ pos + D.length ≤ e) →
      StepsN C n (pos + k) st e st' c →
      ∃ st1 c1 c2 m, m ≤ n ∧ Steps D k st D.length st1 c1 ∧
        StepsN C m (pos + D.length) st1 e st' c2 ∧ c = c1 + c2 := by
  intro n
  induction n with
  | zero =>
    intro k st e st' c h0 hk he h
    by_cases hkl : k = D.length
    · subst hkl; exact ⟨st, 0, c, 0, Nat.le_refl _, .refl, h, (Cost.zero_add c).symm⟩
    · cases h with
      | refl => omega
  | succ n ih =>
    intro k st e st' c h0 hk he h
    by_cases hkl : k = D.length
    · subst hkl; exact ⟨st, 0, c, n + 1, Nat.le_refl _, .refl, h, (Cost.zero_add c).symm⟩
    · obtain ⟨n', i, pc', s1, c0, c', hn, hf, hs, hr, rfl⟩ := h.inv (by omega)
      cases hn
      obtain ⟨i', hD, hC⟩ := fetch_inside hc h0 (show k < (D.length : Int) by omega)
      rw [hC] at hf; cases hf
      rw [stepI_shift] at hs
      have hw := hwf k i st hD
      obtain ⟨st1, c1, c2, m, hm, hrun, hrest, rfl⟩ :=
        ih (stepI i k st).1 (stepI i k st).2.1 e st' c' hw.1 hw.2 he
          (by have := congrArg Prod.fst hs; simp at this; rw [← this] at hr
              have h2 := congrArg (fun x => x.2.1) hs; simp at h2; rw [← h2] at hr; exact hr)
      have hc0 : c0 = (stepI i k st).2.2 := by have := congrArg (fun x => x.2.2) hs; simpa using this.symm
      refine ⟨st1, c0 + c1, c2, m, Nat.le_succ_of_le hm, ?_, hrest, (Cost.add_assoc _ _ _).symm⟩
      rw [hc0]; exact .step hD rfl hrun


/-- **Decomposition**: a run from the start of `s`'s code ending outside it is a
source run of `s` followed by a run from `s`'s end. -/
theorem decompose : ∀ s, AsmWF s → ∀ n C pos st e st' c, CodeAt C pos (compile s) →
    (e < pos ∨ pos + L s ≤ e) → StepsN C n pos st e st' c →
    ∃ st1 c1 c2 m, m ≤ n ∧ Eval s st st1 c1 ∧ StepsN C m (pos + L s) st1 e st' c2 ∧ c = c1 + c2
  | .basic b, _, n, C, pos, st, e, st', c, hc, he, h => by
    have hwf : BlockWF [Instr.basic b] := fun k i s hf => by
      obtain ⟨h0, hlt, hget⟩ := fetch_some hf
      simp at hlt; have : k = 0 := by omega
      subst this; simp at hget; subst hget; simp [stepI]
    obtain ⟨st1, c1, c2, m, hm, hrun, hrest, hcost⟩ :=
      block_exit hc hwf n 0 st e st' c (by omega) (by simp) he (h.cast (by omega))
    have hsingle := Steps.single (C := [Instr.basic b]) (pc := 0) (s := st) (i := .basic b) (by simp [fetch])
    obtain ⟨e1, e2⟩ := Steps.det (fetch_end _) hrun (hsingle.cast rfl (by simp [stepI, compile]) rfl)
    subst e1 e2
    exact ⟨_, _, c2, m, hm, .basic, hrest, hcost⟩
  | .asm D, hwf, n, C, pos, st, e, st', c, hc, he, h => by
    obtain ⟨st1, c1, c2, m, hm, hrun, hrest, hcost⟩ :=
      block_exit hc hwf n 0 st e st' c (by omega) (by omega) he (h.cast (by omega))
    exact ⟨st1, c1, c2, m, hm, .asm hrun, hrest, hcost⟩
  | .seq s t, ⟨ws, wt⟩, n, C, pos, st, e, st', c, hc, he, h => by
    simp only [L, compile, List.length_append] at hc he ⊢
    push_cast at he ⊢
    obtain ⟨st1, c1, c2, m1, hm1, ev1, r1, rfl⟩ :=
      decompose s ws n C pos st e st' c hc.left (by lenomega) h
    obtain ⟨st2, c3, c4, m2, hm2, ev2, r2, rfl⟩ :=
      decompose t wt m1 C _ st1 e st' c2 hc.right (by lenomega) r1
    exact ⟨st2, c1 + c3, c4, m2, Nat.le_trans hm2 hm1, .seq ev1 ev2,
      r2.cast (by lenomega), (Cost.add_assoc _ _ _).symm⟩
  | .ifz r s t, ⟨ws, wt⟩, n, C, pos, st, e, st', c, hc, he, h => by
    simp only [L, compile, List.length_append, List.length_singleton] at hc he ⊢
    push_cast at he ⊢
    obtain ⟨n', i, pc', s1, c0, c', rfl, hf, hs, hr, rfl⟩ := h.inv (by omega)
    rw [hc.left.left.left.one] at hf; cases hf
    simp only [stepI] at hs
    by_cases hz : st.regs r = 0
    · rw [if_pos hz] at hs; cases hs
      obtain ⟨st1, c1, c2, m, hm, ev, rr, rfl⟩ :=
        decompose s ws n' C _ st e st' _ hc.right (by lenomega)
          (hr.cast (by lenomega))
      exact ⟨st1, brC + c1, c2, m, Nat.le_succ_of_le hm, .ifz_z hz ev,
        rr.cast (by lenomega), (Cost.add_assoc _ _ _).symm⟩
    · rw [if_neg hz] at hs; cases hs
      obtain ⟨st1, c1, c2, m, hm, ev, rr, rfl⟩ :=
        decompose t wt n' C _ st e st' _ hc.left.left.right (by lenomega)
          (hr.cast (by lenomega))
      obtain ⟨m', i, pc', s2, c0, c'', rfl, hf, hs, hr2, rfl⟩ := rr.inv (by lenomega)
      obtain rfl := fetch_eq_of hc.left.right.one (by lenomega) hf
      simp only [stepI] at hs; cases hs
      exact ⟨st1, brC + c1 + brC, c'', m', by omega, .ifz_nz hz ev,
        hr2.cast (by lenomega),
        by simp only [Cost.add_assoc]⟩
  | .whilenz r s, ws, n, C, pos, st, e, st', c, hc, he, h => by
    induction n using Nat.strongRecOn generalizing st c with
    | _ n IH =>
    simp only [L, compile, List.length_append, List.length_singleton] at hc he ⊢
    push_cast at he ⊢
    obtain ⟨n', i, pc', s1, c0, c', rfl, hf, hs, hr, rfl⟩ := h.inv (by omega)
    rw [hc.left.left.one] at hf; cases hf
    simp only [stepI] at hs
    by_cases hz : st.regs r = 0
    · rw [if_pos hz] at hs; cases hs
      exact ⟨st, brC, c', n', Nat.le_succ _, .w_z hz, hr.cast (by omega), rfl⟩
    · rw [if_neg hz] at hs; cases hs
      obtain ⟨st1, c1, c2, m, hm, ev, rr, rfl⟩ :=
        decompose s ws n' C _ st e st' _ hc.left.right (by lenomega)
          (hr.cast (by lenomega))
      obtain ⟨m', i, pc', s2, c0, c'', rfl, hf, hs, hr2, rfl⟩ := rr.inv (by lenomega)
      obtain rfl := fetch_eq_of hc.right.one (by lenomega) hf
      simp only [stepI] at hs; cases hs
      obtain ⟨st3, cw, c3, m3, hm3, evw, r3, rfl⟩ :=
        IH m' (by omega) st1 _ (hr2.cast (by lenomega))
      exact ⟨st3, brC + c1 + brC + cw, c3, m3, by omega, .w_nz hz ev evw,
        r3.cast (by lenomega),
        by simp only [Cost.add_assoc]⟩

/-- **Backward simulation**: every completed machine run of the compiled image
is a source run with the same state and exact cost. -/
theorem compile_complete {s : Stmt} (hw : AsmWF s) {st st' : MSt} {c : Cost Res}
    (h : Steps (compile s) 0 st (compile s).length st' c) : Eval s st st' c := by
  obtain ⟨n, hn⟩ := StepsN.ofSteps h
  obtain ⟨st1, c1, c2, m, _, ev, rest, rfl⟩ :=
    decompose s hw n (compile s) 0 st _ st' c (codeAt_self _) (by lenomega) hn
  obtain ⟨e1, e2⟩ := StepsN.at_end (fetch_end _) (rest.cast (by lenomega))
  subst e1 e2; rw [Cost.add_zero]; exact ev

/-- **Exact equivalence** of source and machine semantics. -/
theorem compile_iff {s : Stmt} (hw : AsmWF s) (st st' : MSt) (c : Cost Res) :
    Eval s st st' c ↔ Steps (compile s) 0 st (compile s).length st' c :=
  ⟨compile_run, compile_complete hw⟩

/-- **Divergence is preserved**: if the source has no terminating run, the
compiled code never reaches its end. -/
theorem diverge_preserved {s : Stmt} (hw : AsmWF s) {st : MSt}
    (hdiv : ∀ st' c, ¬ Eval s st st' c) : ∀ st' c, ¬ Steps (compile s) 0 st (compile s).length st' c :=
  fun st' c h => hdiv st' c (compile_complete hw h)

end FormLang.Isa
