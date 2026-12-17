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

theorem Blocked.measured {ram origin f nonce n bank x cs es bad xs a k}
    (h : Blocked ram origin f nonce n bank x cs es bad xs a k) (small : counter x ≤ n) :
    Controller.Measured x (es.take xs.length) bad k := by
  induction h with
  | stop pick _ _ overflow =>
    apply Controller.Measured.nil
    exact Eq.trans (by unfold counter; rw [overflow.memory]) pick.frame.count
  | @hit n s t x sel m c cs e es y w b j bad xs a k pick _ _ d _ ih =>
    have bound : counter sel ≤ n := by rw [pick.frame.count]; exact small
    have first := d.measure bound
    have next : counter (Controller.complete b e.frame.owner) ≤ n+1 :=
      Nat.le_trans (Nat.le_of_eq first.count) (Nat.add_le_add bound (List.length_filterMap_le _ [e]))
    exact (first.append (ih next)).pre pick.frame.count

#print axioms Blocked.measured
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
