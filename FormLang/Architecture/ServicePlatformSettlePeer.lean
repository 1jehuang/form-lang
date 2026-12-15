import FormLang.Architecture.ServicePlatformFinalGate
import FormLang.Architecture.ServicePlatformExitFrame

namespace FormLang.Architecture.ServicePlatformSettlePeer
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)

/-- A's retirement, B's rejoin and stores, and B's exit delivery preserve high quota text. -/
theorem kept {ram x v u s m gf a row n yr zr B lsr} {p : ServiceRun.Pair staged B lsr}
    {z₂ y₂ m₂ user e}
    (g : ServicePlatformExitGate.Delivered ram x v u s m gf a)
    (done : ServicePlatformExitTail.Done p x v s a row n yr zr)
    (pending : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂)
    (last : ServicePlatformFinalGate.Gate ram zr a user (ServicePlatformShimReturn.publish y₂)
      (ServicePlatformInvokePost.postAt .b m₂) gf e)
    (j : Nat) (lo : 0x117000 ≤ j) (hi : j < 0x117c39) : e.ram j = a.ram j := by
  refine (ServicePlatformExitSample.off_at true last.live last.normal j ?_).trans ?_
  · change j < 0x116fc8 ∨ 0x117000 ≤ j
    exact .inr lo
  refine (ServicePlatformResultStatus.off pending.trace.keeps j (.inr (.inr (by omega)))).2.2.trans ?_
  have outside : ServicePlatformStepMemory.Outside j := by
    intro t l hl
    cases t <;> simp only [root] <;> omega
  have h := ServicePlatformContinuePaid.frame (byte (output zr)) j outside (by omega) (by omega)
  have reset := ServicePlatformExitFrame.off g done j (by omega) (by omega) (by omega)
  refine (ServicePlatformShimFrame.off_at .b _ j ?_ ?_).trans
    (((h.resolve_left (by omega)).resolve_left (by omega)).trans reset) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

#print axioms kept
end FormLang.Architecture.ServicePlatformSettlePeer
