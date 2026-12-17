import FormLang.Architecture.ServiceResidentRepeatPartial
import FormLang.Architecture.ServiceResidentRepeatCounter
import FormLang.Architecture.ServiceResidentIssueOccurrence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

theorem Blocked.ordered {ram origin f nonce n bank x cs es bad xs a k}
    (h : Blocked ram origin f nonce n bank x cs es bad xs a k) (keep : Issue.Kept origin x) (small : counter x ≤ n) :
    Packet.Each (fun v e => Within v e ∧ Issue.Occurrence ram f nonce v e) (es.take xs.length) xs := by
  induction h with
  | stop => exact .nil
  | @hit n s t x sel m c cs e es y w b j bad xs a k pick _ o d _ ih =>
    obtain ⟨_, accepted⟩ := o.1.hit
    obtain ⟨_, _, delivery⟩ := d.projected
    have bound : counter sel ≤ n := by rw [pick.frame.count]; exact small
    refine .cons ⟨?_, _, _, _, _, _, _, _, _, _, accepted, d, d.issue.run accepted,
      d.sanitized (keep.stage.transport pick.frame), d.billed⟩ (ih (keep.after pick d) ?_)
    · unfold Within
      rw [delivery.number]
      exact Nat.lt_succ_of_le bound
    · rw [(d.measure bound).count]
      exact Nat.add_le_add bound (List.length_filterMap_le _ _)

#print axioms Blocked.ordered

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
