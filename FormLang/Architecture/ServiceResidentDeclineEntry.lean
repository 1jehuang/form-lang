import FormLang.Architecture.ServiceResidentDeclineWhich

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Recover the mask and operands at the fixed resident search entry. -/
theorem selected {ram x h p st d f k s} (a : Enroll.Started ram x st d h p)
    (live : Done.Entry ram x h p) (dec : Done.Decision ram x h st d f p k s)
    (pc : s.pc = 0x11e4c0) : Enroll.Prepared ram x h s ∧ Mask.Text s.base.m.mem ∧
    s.cx = 0 ∧ s.bx = 0x3fd ∧ s.r12 = 0x3f8 ∧ s.bp ≠ 0 ∧ s.bp < 2^16 ∧
    s.bp &&& h.enabled = s.bp ∧ s.base.r 13 = s.bp := by
  obtain ⟨⟨_, pick⟩, nz, prepared, _⟩ := reached a dec pc
  obtain ⟨bx, r12⟩ := operands live.start pick.mask pick.branch
  have text := (live.source pick.mask.path pick.branch).2.2.1
  refine ⟨prepared, text, pick.branch.cx, bx, r12, ?_⟩
  rw [pick.branch.bp, ← live.installed.mask]
  exact ⟨nz, Mask.small _ _, pick.branch.subset, pick.branch.r13⟩

#print axioms selected

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
