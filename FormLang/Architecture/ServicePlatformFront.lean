import FormLang.Architecture.ServicePlatformFrontPush
import FormLang.Architecture.ServicePlatformFrontCheck
import FormLang.Architecture.ServicePlatformFrontCall
import FormLang.Architecture.ServicePlatformFrontFields
import FormLang.Architecture.ServicePlatformFrontOperands

namespace FormLang.Architecture.ServicePlatformFront
open Backend.X64 BootByteWalk BootInterrupt
open ServicePlatformFrontStep (start Path enter)
open ServicePlatformFrontFields (cpu)

variable {m : Bytes} {i : Bool} {x : XSt}

def called (x : XSt) : BootSerialReturn.S := ⟨cpu x,0x100383,0,[]⟩

/-- Every instruction including the actual CALL. At entry to trace_result,
    RAX holds the incoming root and both comparison flags are clear. -/
theorem path (txt : ServicePlatformYieldText.Text m) (h : Incoming x i)
    (vec : x.m.mem (x.r RSP) = 129 ∨ x.m.mem (x.r RSP) = 128) :
    Path m (start x) (called x) 28 := by
  have push := ServicePlatformFrontPush.push txt x h.cs
  have saved := ServicePlatformFrontOperands.checks h
  have cr := ServicePlatformFrontSave.root h
  unfold called cpu ServicePlatformRouteSample.called BootTraceSample.entry
  generalize save x = y at push saved cr ⊢
  obtain ⟨_,sp,fit,root,vector⟩ := saved
  have checks := ServicePlatformFrontCheck.checks txt y sp fit root
  have branched := ServicePlatformFrontCall.call txt y (by rw [vector]; exact vec)
  have joined := (push.trans checks).trans branched
  rw [cr] at joined
  exact joined

theorem execute (txt : ServicePlatformYieldText.Text m) (h : Incoming x i)
    (vec : x.m.mem (x.r RSP) = 129 ∨ x.m.mem (x.r RSP) = 128) :
    enter m x = some (called x) := ServicePlatformFrontStep.entered (path txt h vec) rfl

#print axioms path
#print axioms execute
end FormLang.Architecture.ServicePlatformFront
