import FormLang.Architecture.ServicePlatformFrontSave
import FormLang.Architecture.BootCallSite

namespace FormLang.Architecture.ServicePlatformResetFlags
open Backend.X64 ServicePlatformFrontSave

private theorem push (x : XSt) (cf zf : Bool) :
    exec1 (.push 0) (flags x cf zf) = flags (exec1 (.push 0) x) cf zf := rfl

private theorem set (x : XSt) (v : Nat) (cf zf : Bool) :
    (flags x cf zf).set 0 v = flags (x.set 0 v) cf zf := rfl

theorem call (x : XSt) (ra : Nat) (cf zf : Bool) :
    BootCallSite.call (flags x cf zf) ra = flags (BootCallSite.call x ra) cf zf := by
  unfold BootCallSite.call
  rw [set, push, set]
  rfl

theorem arguments (x : XSt) (cf zf : Bool) :
    BootExitToReset.arguments (flags x cf zf) = BootExitToReset.arguments x := rfl

end FormLang.Architecture.ServicePlatformResetFlags
