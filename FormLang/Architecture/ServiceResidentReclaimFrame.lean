import FormLang.Architecture.ServiceResidentReclaimPath
import FormLang.Architecture.ServiceResidentReclaimBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter)

/-- Include the three wrapper stores in the caller's frame, not the
backend's narrower six save slots plus staging frame. -/
theorem Boundary.keep {x p t} (h : Boundary x p t) (pre : Ready x) : Frame x t := by
  intro a away
  have lo := pre.lo
  unfold Written at away
  rw [h.frame _ (by unfold region; omega), (ServiceResidentReset.issue pre.toCallReady).mem]
  simp only [X86.upd,ite_eq_right (show a ≠ x.r RSP-8 by omega),
    ite_eq_right (show a ≠ x.r RSP+8 by omega),ite_eq_right (show a ≠ x.r RSP+16 by omega)]

/-- Specialize the physical PC at the pending RET without reducing any
of the program's encoding table in subsequent proofs. -/
theorem retPC : ServicePlatformInitPC.rip 0x1006c0 Scrub.reset 28 = 0x100723 := by
  unfold ServicePlatformInitPC.rip
  rw [show (28 : Int).toNat = 28 from rfl,Scrub.reset_branches.2.2.2.2]

#print axioms Boundary.keep
#print axioms retPC

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
