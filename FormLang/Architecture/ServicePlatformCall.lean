import FormLang.Architecture.ServicePlatformLanding
import FormLang.Architecture.ServicePlatformSnapshot

/-! Startup CALL on the prepared loader projection. This does not establish
reachability of the call site or execute the callee. -/
namespace FormLang.Architecture.ServicePlatformCall
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootWrapped

def before (ram : Bytes) := (ServiceLoader.state staged ram).set RSP (BootInterrupt.frame false)
def after (ram : Bytes) := BootCallSite.call (before ram) 0x10011b

structure Issued (ram : Bytes) : Prop where
  sp : (after ram).r RSP = stack false
  mem : (after ram).m.mem = X86.upd (word ram) (stack false) 0x10011b
  saved : (after ram).m.mem ((after ram).r RSP) = 0x10011b
  keep : ∀ i, BootRestore.Retained i (ServiceLoader.state staged ram) (after ram)
  hit : Dispatch.Low.Hit (before ram).m (stack false) true

private theorem projectHit (x y : XSt) (mem : Nat → Nat)
    (hit : Dispatch.Low.Hit x.m (stack false) true) :
    let z := ServiceExitGate.supervisor x y
    let t : XSt := {z with m := {z.m with mem}}
    Dispatch.Low.Hit (t.set RSP (BootInterrupt.frame false)).m (stack false) true := hit

theorem issued {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) : Issued ram := by
  have hit : Dispatch.Low.Hit (before ram).m (stack false) true := by
    exact projectHit (BootImageEntry.prepare staged) (BootExitContext.user staged false)
      (word (ServiceLoader.load staged ram))
      ((BootImageEntry.admitted Backend.X64ShippedPaired.staged_paired).2.2 false true)
  have sp : (after ram).r RSP = stack false ∧
      (after ram).m.mem = X86.upd (before ram).m.mem (stack false) 0x10011b := by
    have step := BootCallSite.call_step (before ram) 0x10011b hit
    exact ⟨step.1, step.2.2.2.1⟩
  refine ⟨sp.1, ?_, ?_, ?_, hit⟩
  · rw [sp.2]
    change X86.upd (word (ServiceLoader.load staged ram)) _ _ = _
    rw [ServicePlatform.reload h]
  · rw [sp.1, sp.2]
    simp only [X86.upd, ite_true]
  · intro i k _
    have lt : stack false < BootInterrupt.frame i := by cases i <;> decide
    rw [sp.2]
    exact ite_eq_right (show BootInterrupt.frame i + 8*k ≠ stack false by omega)

end FormLang.Architecture.ServicePlatformCall
