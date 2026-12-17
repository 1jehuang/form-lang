import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

/-- Live post-NEXT reader registers in the fixed 64-bit resident projection. -/
theorem ports {origin s st d irq lo q} (start : Mask.Start origin s)
    (a : Done.Choice st d irq s lo q) (nz : Mask.pair d s ≠ 0) :
    q.pc = 0x11e4c0 ∧ q.cx = 0 ∧ q.bx = 0x3fd ∧ q.r12 = 0x3f8 ∧
    q.bp = Mask.pair d s ∧ q.base.r 13 = Mask.pair d s ∧ q.sp = 0x11af90 := by
  obtain ⟨_, _, _, t, clock, _, _, bx, data⟩ := start.accept_ports a.polls a.interrupts
  have eq := (Mask.unique a.mask clock).2
  subst t
  exact ⟨a.branch.pc.trans (ite_eq_right nz), a.branch.cx, bx, data, a.branch.bp,
    a.branch.r13, a.branch.stack⟩

#print axioms ports

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
