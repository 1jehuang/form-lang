import FormLang.Architecture.ServicePlatformSelected
import FormLang.Architecture.ServicePlatformContinueGuard
import FormLang.Architecture.ServicePlatformResultKeep

namespace FormLang.Architecture.ServicePlatformResultBytes
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)

/-- A's reset and B's rejoin preserve the delivered stub and patched INT 129 gate. -/
theorem kept_at {ram x v u s m gf a zr}
    (d : ServicePlatformExitGate.Delivered ram x v u s m gf a)
    (o : ServicePlatformSelected.Selected v a zr)
    (j : Nat) (key : ServicePlatformExitBytes.Key j) :
    ServicePlatformContinueKeep.memory zr j = ServicePlatformIntDescriptor.overlay ram ram j := by
  have delivered := d.kept j key
  unfold ServicePlatformExitBytes.Key at key
  have outside : ServicePlatformStepMemory.Outside j := by
    intro t l hl
    cases t <;> simp only [root] <;> omega
  have h := ServicePlatformContinuePaid.frame (byte (output zr)) j outside (by omega) (by omega)
  have reset := o.off j (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (ServicePlatformShimFrame.off_at .b _ j ?_ ?_).trans
    (((h.resolve_left (by omega)).resolve_left (by omega)).trans (reset.trans delivered)) <;>
    simp only [Guest.Shim.slotPA, root] <;> omega

theorem kept {ram x v u s m gf a row n yr zr B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformExitGate.Delivered ram x v u s m gf a)
    (o : ServicePlatformExitTail.Done p x v s a row n yr zr)
    (j : Nat) (key : ServicePlatformExitBytes.Key j) :
    ServicePlatformContinueKeep.memory zr j = ServicePlatformIntDescriptor.overlay ram ram j :=
  kept_at d (ServicePlatformSelected.project d o) j key

#print axioms kept_at
#print axioms kept
end FormLang.Architecture.ServicePlatformResultBytes
