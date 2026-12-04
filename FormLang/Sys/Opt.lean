import FormLang.Sys.Exec

/-!
# A verified optimization pass, with a cost guarantee

`opt` rewrites source programs bottom-up:

* `skip ; s ⇒ s` and `s ; skip ⇒ s` (zero-cost cleanup),
* `li r n ; li r m ⇒ li r m` (dead store to a register: one instruction saved),
* `ifz r s s ⇒ ...` is left alone (control flow is charged, not guessed).

`opt_sound`: the optimized program reaches **the same final state** with a cost
vector that is **pointwise no larger**. Composing with `compile_correct`, the
optimized machine code is never slower on any resource than the stated source
cost (`opt_isa`). `opt_li_li` shows the pass is a strict improvement where it fires.
-/

set_option linter.deprecated false

namespace FormLang.Isa

/-- One local rewrite at a sequence node. -/
def optSeq : Stmt → Stmt → Stmt
  | .asm [], t => t
  | s, .asm [] => s
  | .basic (.li r n), .basic (.li r' m) => if r = r' then .basic (.li r' m) else
      .seq (.basic (.li r n)) (.basic (.li r' m))
  | s, t => .seq s t

def opt : Stmt → Stmt
  | .seq s t => optSeq (opt s) (opt t)
  | .ifz r s t => .ifz r (opt s) (opt t)
  | .whilenz r s => .whilenz r (opt s)
  | s => s

theorem cost_le_add_left (a b : Cost Res) : b ≤ a + b := fun r => by simp

theorem upd_upd (f : Nat → Nat) (k a b : Nat) : upd (upd f k a) k b = upd f k b := by
  funext j; unfold upd; split <;> rfl

theorem optSeq_sound {a b : Stmt} {st st1 st2 : MSt} {c1 c2 : Cost Res}
    (h1 : Eval a st st1 c1) (h2 : Eval b st1 st2 c2) :
    ∃ c, c ≤ c1 + c2 ∧ Eval (optSeq a b) st st2 c := by
  unfold optSeq
  split
  · cases h1 with
    | asm hs => cases hs with
      | refl => exact ⟨c2, by rw [Cost.zero_add]; exact Cost.le_refl _, h2⟩
      | step hf => simp [fetch] at hf
  · cases h2 with
    | asm hs => cases hs with
      | refl => exact ⟨c1, by rw [Cost.add_zero]; exact Cost.le_refl _, h1⟩
      | step hf => simp [fetch] at hf
  · split
    · subst_vars
      cases h1; cases h2
      refine ⟨_, cost_le_add_left _ _, ?_⟩
      simp only [execB, upd_upd]
      exact .basic
    · exact ⟨_, Cost.le_refl _, .seq h1 h2⟩
  · exact ⟨_, Cost.le_refl _, .seq h1 h2⟩

/-- **Optimizer soundness with cost**: same final state, cost no larger on every
resource. -/
theorem opt_sound {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    ∃ c', c' ≤ c ∧ Eval (opt s) st st' c' := by
  induction h with
  | basic => exact ⟨_, Cost.le_refl _, .basic⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨c1, l1, e1⟩ := ih1; obtain ⟨c2, l2, e2⟩ := ih2
    obtain ⟨c, l, e⟩ := optSeq_sound e1 e2
    exact ⟨c, Cost.le_trans l (Cost.add_le_add l1 l2), e⟩
  | ifz_z hz _ ih =>
    obtain ⟨c, l, e⟩ := ih
    exact ⟨_, Cost.add_le_add (Cost.le_refl _) l, .ifz_z hz e⟩
  | ifz_nz hz _ ih =>
    obtain ⟨c, l, e⟩ := ih
    exact ⟨_, Cost.add_le_add (Cost.add_le_add (Cost.le_refl _) l) (Cost.le_refl _), .ifz_nz hz e⟩
  | w_z hz => exact ⟨_, Cost.le_refl _, .w_z hz⟩
  | w_nz hz _ _ ih1 ih2 =>
    obtain ⟨c1, l1, e1⟩ := ih1; obtain ⟨c2, l2, e2⟩ := ih2
    exact ⟨_, Cost.add_le_add (Cost.add_le_add (Cost.add_le_add (Cost.le_refl _) l1)
      (Cost.le_refl _)) l2, .w_nz hz e1 e2⟩
  | asm hs => exact ⟨_, Cost.le_refl _, .asm hs⟩

/-- **End to end**: the optimized machine code runs from the same start to the
same final state as the source, and costs no more on any resource. -/
theorem opt_isa {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    ∃ c', c' ≤ c ∧ Steps (compile (opt s)) 0 st (compile (opt s)).length st' c' :=
  let ⟨c', l, e⟩ := opt_sound h; ⟨c', l, compile_run e⟩

/-- Where it fires, the pass strictly improves: one instruction saved. -/
theorem opt_li_li (r n m : Nat) (st : MSt) :
    Eval (opt (.seq (.basic (.li r n)) (.basic (.li r m)))) st
      (execB (.li r m) st) (mk 1 0 0 0) := by
  simp only [opt, optSeq]; exact .basic

end FormLang.Isa
