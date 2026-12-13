import FormLang.Stage2.Resource
import FormLang.Backend.Rv64Proof

namespace FormLang.Stage2.SafeLink
open Isa Backend.Rv64 SelfHost.Stage1

/-- Dynamic safety obligations on the selected path of a loop-free statement. -/
def OK : Stmt → MSt → Prop
  | .basic b, s => Safe Resource.memoryEnd (.basic b) s
  | .seq a b, s => OK a s ∧ OK b (lrun a s)
  | .ifz r a b, s => if s.regs r = 0 then OK a s else OK b s
  | .asm [], _ => True
  | _, _ => False

inductive Run : Stmt → MSt → MSt → Prop where
  | basic {b s} : Safe Resource.memoryEnd (.basic b) s → Run (.basic b) s (execB b s)
  | skip {s} : Run (.asm []) s s
  | seq {a b s t u} : Run a s t → Run b t u → Run (.seq a b) s u
  | ifz_z {r a b} {s t : MSt} : s.regs r = 0 → Run a s t → Run (.ifz r a b) s t
  | ifz_nz {r a b} {s t : MSt} : s.regs r ≠ 0 → Run b s t → Run (.ifz r a b) s t
  | w_z {r a} {s : MSt} : s.regs r = 0 → Run (.whilenz r a) s s
  | w_nz {r a} {s t u : MSt} : s.regs r ≠ 0 → Run a s t → Run (.whilenz r a) t u → Run (.whilenz r a) s u

theorem Run.lf {a : Stmt} {s : MSt} (hf : LoopFree a = true) (h : OK a s) :
    Run a s (lrun a s) := by
  induction a generalizing s with
  | basic b => exact .basic h
  | seq a b ia ib =>
    simp only [LoopFree, Bool.and_eq_true] at hf
    simp only [OK] at h
    exact .seq (ia hf.1 h.1) (ib hf.2 h.2)
  | ifz r a b ia ib =>
    simp only [LoopFree, Bool.and_eq_true] at hf
    by_cases hz : s.regs r = 0
    · simp only [OK, lrun, hz, ite_true] at h ⊢
      exact .ifz_z hz (ia hf.1 h)
    · simp only [OK, lrun, hz, ite_false] at h ⊢
      exact .ifz_nz hz (ib hf.2 h)
  | whilenz => simp [LoopFree] at hf
  | asm d => cases d with
    | nil => exact .skip
    | cons => simp [LoopFree] at hf

/-- Loop rule with a decreasing variant and a prescribed final state. -/
theorem Run.loop {r : Nat} {a : Stmt} {t : MSt} (I : Nat → MSt → Prop)
    (exit : ∀ n s, I n s → s.regs r = 0 → s = t)
    (step : ∀ n s, I n s → s.regs r ≠ 0 → ∃ u m, Run a s u ∧ m < n ∧ I m u) :
    ∀ n s, I n s → Run (.whilenz r a) s t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro s hi
    by_cases hz : s.regs r = 0
    · rw [← exit n s hi hz]
      exact .w_z hz
    · obtain ⟨u, m, body, lt, hu⟩ := step n s hi hz
      exact .w_nz hz body (ih m lt u hu)

theorem Run.eval {a s t} (h : Run a s t) : ∃ c, Eval a s t c := by
  induction h with
  | basic => exact ⟨_, .basic⟩
  | skip => exact ⟨_, .asm .refl⟩
  | seq _ _ ia ib => exact ⟨_, .seq ia.choose_spec ib.choose_spec⟩
  | ifz_z hz _ ih => exact ⟨_, .ifz_z hz ih.choose_spec⟩
  | ifz_nz hz _ ih => exact ⟨_, .ifz_nz hz ih.choose_spec⟩
  | w_z hz => exact ⟨_, .w_z hz⟩
  | w_nz hz _ _ ia ib => exact ⟨_, .w_nz hz ia.choose_spec ib.choose_spec⟩

end FormLang.Stage2.SafeLink
