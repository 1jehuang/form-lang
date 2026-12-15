import FormLang.Architecture.ServicePlatformContinueWarm
import FormLang.Architecture.ServicePlatformShimFrame

namespace FormLang.Architecture.ServicePlatformContinueKeep
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformContinueEntry (Resumed)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformShimFrame (off_at)

def memory (zr : XSt) := ServicePlatformShimLive.postAt .b
  (ServicePlatformContinuePaid.post (byte (output zr)))

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr : XSt}
  {a : ServicePlatformIntRun.Event} {scratch : Sys.X86Trap.St} {b : ServicePlatformFirstResume.Output}

theorem text (r : Resumed p v zr a scratch b) : ServicePlatformInvokeText.Text (memory zr) := by
  intro j lo hi
  refine (off_at .b _ j ?_ ?_).trans (r.text j lo hi) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

theorem exterior (r : Resumed p v zr a scratch b) (j : Nat) (outside : ¬ ServicePlatform.reserved j) :
    memory zr j = a.ram j := by
  unfold ServicePlatform.reserved at outside
  refine (off_at .b _ j ?_ ?_).trans (r.exterior j outside) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

private theorem unchanged (zr : XSt) (j : Nat)
    (away : j < 0x1010c4 ∨ (0x109000 ≤ j ∧ j < 0x10d000) ∨ 0x113000 ≤ j) :
    memory zr j = byte (output zr) j := by
  have outside : ServicePlatformStepMemory.Outside j := by
    intro t l hl
    cases t <;> simp only [root] <;> omega
  have h := ServicePlatformContinuePaid.frame (byte (output zr)) j outside (by omega) (by omega)
  refine (off_at .b _ j ?_ ?_).trans ((h.resolve_left (by omega)).resolve_left (by omega)) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

theorem saved (zr : XSt) (i : Bool) (j : Nat) (hj : j < 22) :
    word (memory zr) (BootInterrupt.frame i + 8*j) =
    word (byte (output zr)) (BootInterrupt.frame i + 8*j) := by
  apply ServicePlatformYieldState.agree
  intro k lo hi
  have bounds : (0x109000 ≤ BootInterrupt.frame i ∧ BootInterrupt.frame i + 176 ≤ 0x10d000) ∨
      0x113000 ≤ BootInterrupt.frame i := by cases i <;> decide
  exact unchanged zr k (by omega)

theorem ledger (zr : XSt) (j : Nat) (key : ServiceLoaderTrace.QuotaKey j) :
    word (memory zr) j = word (byte (output zr)) j := by
  apply ServicePlatformYieldState.agree
  intro k lo hi
  unfold ServiceLoaderTrace.QuotaKey at key
  exact unchanged zr k (by omega)

#print axioms text
#print axioms exterior
#print axioms saved
#print axioms ledger
end FormLang.Architecture.ServicePlatformContinueKeep
