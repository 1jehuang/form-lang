import FormLang.Architecture.ServicePlatformContinueEntry
import FormLang.Architecture.ServicePlatformShimLive

/-! The delayed job uses only its own retained request. Rebase the warm
register projection on B's live bytes without a premise about A's wiped
request. The first four translated reads have already happened. -/
namespace FormLang.Architecture.ServicePlatformContinueWarm
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformContinueEntry (Resumed)
open ServicePlatformContinuePaid renaming post → afterB
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformShimWarm (userAt)
open ServicePlatformFirstResume (Output)
open ServicePlatformShimLive (Live)

variable {B : Nat} {lsr : Nat → Nat} {p : ServiceRun.Pair staged B lsr} {v zr : XSt}
  {a : ServicePlatformIntRun.Event} {scratch : Sys.X86Trap.St} {b : Output}
  (r : Resumed p v zr a scratch b)

include r

theorem start : Guest.Call.Start staged .b (userAt .b b (afterB (byte (output zr)))) := by
  rw [userAt,r.registers]
  exact BootSecondEntry.rebase p.d.guest.start fun j hj =>
    (r.page j (by omega)).trans (p.d.guest.start.ready.data j hj).symm

theorem live :
    Live (userAt .b b (afterB (byte (output zr)))) (afterB (byte (output zr))) .b := by
  have ready := start r
  refine ⟨r.tables,?_,ServicePlatformContinueText.shim r.text,?_,rfl,rfl,rfl,ready.ptr,ready.rsp,rfl⟩
  · exact ServicePlatformShimFixed.idem _ .b 0
  · intro u hu
    have eq := hu.resolve_left (by intro eq; cases eq)
    subst u
    exact r.page

#print axioms start
#print axioms live
end FormLang.Architecture.ServicePlatformContinueWarm
