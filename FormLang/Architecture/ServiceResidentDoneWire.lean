import FormLang.Architecture.ServiceResidentDoneReply
import FormLang.Architecture.ServiceResidentMaskChecked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Sys.KResident.Review (Book)

/-- The paid empty-batch walk supplies the entire STOP suffix in the resident projection. -/
theorem Entry.checked {ram x h s inputs st d j tr u book lo hi f} (a : Entry ram x h s)
    (c : Mask.Checked ram x inputs st d j h [] tr u book s lo hi)
    (en : Mask.Enough f s.reads (lo-s.reads-1)) :
    ∃ v t, Mask.Continued ram x inputs st d j h [] tr u book s lo hi f v ∧
      Reply x st d f s (Mask.acceptedCost (lo-s.reads) (hi-lo) + bill st hi j true 12)
        j true (Traffic.send (done 0)) t ∧ t.base.m.mem = v.base.m.mem := by
  obtain ⟨v,walk⟩ := c.enough f en
  obtain ⟨t,r,mem⟩ := a.reply walk.run walk.selected c.mask walk.suffix
  have len : (Traffic.send (done 0)).length = 12 := by
    rw [Traffic.send, List.length_map, done, List.length_append,
      show "DONE".toUTF8.toList.length = 4 by decide +kernel]
    rfl
  rw [walk.cursor, r.complete rfl, len] at r
  exact ⟨v,t,walk,r,mem⟩

#print axioms Entry.checked

end FormLang.Architecture.ServiceResidentWitnessElf.Done
