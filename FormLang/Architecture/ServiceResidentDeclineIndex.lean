import FormLang.Architecture.ServiceResidentDeclineEntry

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Search starts after the enrollment header and both mask bytes. -/
theorem position {ram x h p st d f k s} (a : Enroll.Started ram x st d h p)
    (dec : Done.Decision ram x h st d f p k s) (pc : s.pc = 0x11e4c0) :
    s.rx = h.bytes.length + 2 := by
  obtain ⟨_, pick⟩ := (reached a dec pc).1
  rw [pick.branch.count, a.rx]

#print axioms position

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
