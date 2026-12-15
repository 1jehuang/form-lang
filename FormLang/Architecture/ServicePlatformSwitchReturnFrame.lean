import FormLang.Architecture.ServicePlatformSwitchSegments
import FormLang.Architecture.ServicePlatformSwitchQuota

namespace FormLang.Architecture.ServicePlatformSwitchReturnFrame
open ServicePlatformSwitchSegments (step run)

/-- Any successful cuts of the segment and pop runs preserve these modeled
slot fields. This says nothing about physical segment loads. -/
theorem kept {s t : Sys.X86Trap.St} {bs mid tail : List UInt8} {u : Sys.X86Trap.St} {j k : Nat}
    (p : ServicePlatformSwitchSegments.run j bs s = some (mid,u))
    (q : ServicePlatformSwitchPops.run k mid u = some (tail,t)) :
    t.mem = s.mem ∧ t.rsp0 = s.rsp0 ∧ t.gs = s.gs ∧ t.kgs = s.kgs := by
  induction j generalizing bs s with
  | zero =>
    simp [run] at p
    obtain ⟨_, rfl⟩ := p
    exact ServicePlatformSwitchQuota.kept q
  | succ j ih =>
    rw [run] at p
    cases h : step bs s with
    | none => simp [h] at p
    | some pair =>
      obtain ⟨rest, v⟩ := pair
      rw [h] at p
      have kept := ih (bs := rest) (s := v) p
      unfold step at h
      split at h <;> (try split at h) <;> simp at h
      all_goals
        obtain ⟨_, rfl⟩ := h
        exact kept

end FormLang.Architecture.ServicePlatformSwitchReturnFrame
