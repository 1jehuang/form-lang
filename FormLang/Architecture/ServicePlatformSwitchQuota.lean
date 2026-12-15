import FormLang.Architecture.ServicePlatformSwitchPops

namespace FormLang.Architecture.ServicePlatformSwitchQuota
open Sys.X86Trap (St)
open ServicePlatformSwitchPops (step run)

private theorem step_kept {s t : St} {bs tail : List UInt8}
    (ok : step bs s = some (tail,t)) :
    t.mem = s.mem ∧ t.rsp0 = s.rsp0 ∧ t.gs = s.gs ∧ t.kgs = s.kgs := by
  unfold step at ok
  split at ok
  · simp [Backend.X64Trap.eval, Sys.X86Trap.step] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Backend.X64Trap.eval, Sys.X86Trap.term] at ok
    split at ok <;> simp at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  · split at ok <;> simp at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every successful cut preserves the slot memory and stack source. -/
theorem kept {s t : St} {bs tail : List UInt8} {j : Nat}
    (ok : run j bs s = some (tail,t)) :
    t.mem = s.mem ∧ t.rsp0 = s.rsp0 ∧ t.gs = s.gs ∧ t.kgs = s.kgs := by
  induction j generalizing bs s with
  | zero =>
    simp [run] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    rw [run] at ok
    cases h : step bs s with
    | none => simp [h] at ok
    | some p =>
      obtain ⟨rest, u⟩ := p
      rw [h] at ok
      obtain ⟨a,b,c,d⟩ := ih (bs := rest) (s := u) ok
      obtain ⟨e,f,g,k⟩ := step_kept h
      exact ⟨a.trans e, b.trans f, c.trans g, d.trans k⟩

end FormLang.Architecture.ServicePlatformSwitchQuota
