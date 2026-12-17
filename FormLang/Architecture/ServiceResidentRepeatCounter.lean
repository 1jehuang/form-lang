import FormLang.Architecture.ServiceResidentRefill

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

def Within (x : XSt) (e : Entry) : Prop := counter x < e.number

theorem sweep {ram f nonce last x cs es z xs ops a k}
    (p : Issue.Sweep ram f nonce last x cs es z xs ops a k)
    (small : counter x ≤ x.m.mem 0x11b400) : Packet.Each Within es xs := by
  induction p with
  | idle => exact .nil
  | @hit x u v w b z m c cs e es n s t xs ops a j k _ pick _ _ _ d _ ih =>
    obtain ⟨_, _, delivery⟩ := d.projected
    have bound : counter u ≤ n := by
      rw [← delivery.before.seq, pick.frame.count, pick.frame.keep 0x11b400
        (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)]
      exact small
    refine .cons (by unfold Within; rw [delivery.number]; exact Nat.lt_succ_of_le bound) (ih ?_)
    have frame := Scheduler.advance_frame (Controller.publish b e.frame.owner)
    have seq : (Controller.complete b e.frame.owner).m.mem 0x11b400 = e.number :=
      (frame.keep 0x11b400 (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)).trans d.output.number
    rw [seq, (d.measure bound).count, delivery.number]
    exact Nat.add_le_add bound (List.length_filterMap_le _ _)

#print axioms sweep

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
