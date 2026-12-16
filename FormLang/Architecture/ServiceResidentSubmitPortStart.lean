import FormLang.Architecture.ServiceResidentInterleave

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- The selected endpoint of the fixed resident projection retains both UART ports. -/
theorem ports {ram x inputs st d j h bs tr u book s lo hi f v}
    (c : Mask.Checked ram x inputs st d j h bs tr u book s lo hi)
    (en : Mask.Enough f s.reads (lo-s.reads-1))
    (a : Mask.Continued ram x inputs st d j h bs tr u book s lo hi f v) :
    v.bx = 0x3fd ∧ v.r12 = 0x3f8 := by
  obtain ⟨_, _, _, t, clock, _, _, regs⟩ := c.live.start.accept_ports c.seen en
  rw [(Mask.unique a.run clock).2]
  exact regs

#print axioms ports

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
