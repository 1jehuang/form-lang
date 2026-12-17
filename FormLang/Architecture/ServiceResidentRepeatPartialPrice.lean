import FormLang.Architecture.ServiceResidentRepeatPartial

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
open ServiceResidentCalls (work)

theorem Blocked.invoice {ram origin f nonce n bank x cs es bad xs a k}
    (h : Blocked ram origin f nonce n bank x cs es bad xs a k) :
    k = (((es.take xs.length).filterMap work).map ServiceResident.price).sum ∧
    a = Scheduler.cost (cs.take (xs.length+1)) + 18*xs.length + 20 +
      Packet.bill (es.take xs.length) + Issue.bill (es.take xs.length) xs := by
  rw [← ServiceResident.billed_total]
  induction h with
  | stop => simp [Scheduler.cost, Packet.bill, Issue.bill] <;> omega
  | hit _ _ _ d _ ih =>
    simp only [List.length_cons, List.take_succ_cons]
    constructor
    · rw [List.map_cons, List.sum_cons, d.billed, ih.1]
    · rw [Scheduler.cost_cons, ih.2, Issue.elapsed, Issue.ticks, Issue.current, Issue.bill]
      simp only [Packet.bill, List.map_cons, List.sum_cons]
      omega

#print axioms Blocked.invoice

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
