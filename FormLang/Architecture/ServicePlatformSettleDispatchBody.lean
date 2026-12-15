import FormLang.Architecture.ServicePlatformStepBody
import FormLang.Architecture.ServicePlatformSettleDispatchFrame

namespace FormLang.Architecture.ServicePlatformSettleDispatchBody
open Backend.X64 BootCallSite ServicePlatformStep ServicePlatformInitPC

/-- Dispatch fetches from the live 73-byte interval through its final RET. -/
theorem body {x i keep z k} (h : BootCallSite.Ready x i keep)
    (txt : ServicePlatformYieldText.Text (ServicePlatformInitBytes.byte x))
    (path : XSteps Dispatch.program 0 (BootCallSite.issue service x) 24 z k)
    (dest : Guest.RetAccess.destination z = some 0x100326) :
    ServicePlatformStep.Steps (fun a _ => 0x100640 ≤ a ∧ a < 0x100689)
      0x100640 (BootCallSite.issue service x) 0x100326 (exec1 .ret z) (k+1) := by
  have last : fetchX Dispatch.program 24 = some .ret := rfl
  have cut {p t j ins} (pre : XSteps Dispatch.program 0 (issue service x) p t j)
      (f : fetchX Dispatch.program p = some ins) :
      (0x100640 ≤ rip 0x100640 Dispatch.program p ∧ rip 0x100640 Dispatch.program p < 0x100689) ∧
      ServicePlatformInitDecode.Instruction (ServicePlatformInitBytes.byte t) 0x100640
        Dispatch.program p ins := by
    have live := (ServicePlatformSettleDispatchFrame.code h pre).trans txt.dispatch
    have enc := Dispatch.encoded.trans (congrArg Except.ok live.symm)
    have inst := ServicePlatformInitDecode.instruction enc (fnCode_xok Dispatch.native_lowers) f
    obtain ⟨lo,hi⟩ := inst.bounds
    change _ ≤ 0x100689 at hi
    exact ⟨⟨lo, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right inst.size) hi⟩, inst⟩
  have lifted := ServicePlatformStepBody.liftPath
      (C := fun a _ => 0x100640 ≤ a ∧ a < 0x100689) (base := 0x100640) (by decide) path (by
    intro p t j pre
    obtain ⟨_,_,ins,f⟩ := ServicePlatformLaunch.before_ret path last pre
    obtain ⟨range,inst⟩ := cut pre f
    exact ⟨range,ins,inst⟩)
  obtain ⟨range,ret⟩ := cut path last
  refine lifted.trans (Steps.one range ?_)
  have high := Nat.le_trans (show 0x10050b ≤ 0x100640 by decide) range.1
  rw [step, fetch, decodeWindow, ite_eq_right (by omega), ite_eq_left high,
    ServicePlatformStepWidth.decode ret]
  change popPC z = _
  rw [popPC,dest]
  rfl

#print axioms body
end FormLang.Architecture.ServicePlatformSettleDispatchBody
