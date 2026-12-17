import FormLang.Architecture.ServiceResidentCustodyWitness

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
/-- Absolute receive index at each publication. Only the part through this
row is decoded; the current ACK is not an input to the charge. -/
def Positions (h : Header) (u : State) (base limit : Nat) (input : List UInt8)
    (es : List Entry) (rows : List Row) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃row : Row⦄, rows[i]? = some row → row.io.rx ≤ limit ∧
    ∃ rx rest, input = rx ++ rest ∧ row.io.rx = base + rx.length ∧
      Charge.entries h u rx = es.take (i+1)

theorem valid {h u b next output bs es w}
    (s : Dialogue h u next output (b :: bs) es w) : Batch.Valid h u b := by
  cases s with | turn ok => exact ok

#print axioms Positions
#print axioms valid

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
