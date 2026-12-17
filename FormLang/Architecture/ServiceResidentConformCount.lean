import FormLang.Architecture.ServiceResidentConformRecovery
import FormLang.Architecture.ServiceResidentConformWire
import FormLang.Architecture.ServiceResidentConformEnd

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)

theorem turn_rx {ram x h f st d irq p rows k m dst}
    (r : Turn ram x h f st d irq p rows k m dst) : p.io.rx ≤ rx dst := by
  cases r with
  | broken failed =>
    cases failed with
    | refused tx recov => exact Nat.le_of_eq (recov.rx.trans tx.rx).symm
  | quiet sent _ =>
    cases sent with
    | sent tx => exact Nat.le_of_eq tx.rx.symm
  | parked sent miss =>
    cases sent with
    | sent tx => exact Nat.le_of_eq (miss.consumed.trans tx.rx).symm
  | stop sent read _ =>
    cases sent with
    | sent tx => exact Nat.le_trans (Nat.le_of_eq tx.rx.symm) (mask_rx read)
  | declined input read => exact abort_rx input read
  | served input run last =>
    rw [← arrives last]
    refine Nat.le_trans ?_ (chain_rx run.path)
    simp only [Repeat.channels, (received input run.loaded).1]
    exact Nat.le_add_right _ _

theorem session_rx {ram x h f st d irq p xs dst}
    (r : Session ram x h f st d irq p xs dst) : p.io.rx ≤ rx dst := by
  induction r with
  | nil => exact Nat.le_refl _
  | last _ turn _ => exact turn_rx turn
  | more _ turn _ ih => exact Nat.le_trans (turn_rx turn) ih

theorem first_rx {ram x ie st d irq q v h b s j y f rows out xs dst}
    (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst) : v.rx ≤ rx dst := by
  refine Nat.le_trans (chain_rx r.first.path) ?_
  cases r.rest with
  | drained _ _ later => exact session_rx later
  | refused => exact Nat.le_refl _

#print axioms turn_rx
#print axioms session_rx
#print axioms first_rx

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
