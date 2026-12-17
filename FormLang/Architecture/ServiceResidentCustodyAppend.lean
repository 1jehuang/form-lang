import FormLang.Architecture.ServiceResidentCustodyPosition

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

theorem Positions.append {h u b base limit input es} {rows later : List Row}
    (ok : Batch.Valid h u b) (len : rows.length = (play u b).entries.length)
    (front : Positions h u base limit (b.bytes ++ (play u b).acks h.nonce ++ input)
      ((play u b).entries ++ es) rows)
    (back : Positions h (play u b).after
      (base + b.bytes.length + ((play u b).acks h.nonce).length) limit input es later) :
    Positions h u base limit (b.bytes ++ (play u b).acks h.nonce ++ input)
      ((play u b).entries ++ es) (rows ++ later) := by
  intro i row atRow
  by_cases lt : i < rows.length
  · rw [List.getElem?_append_left lt] at atRow
    exact front atRow
  rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at atRow
  obtain ⟨bound, rx, rest, split, pos, charge⟩ := back atRow
  refine ⟨bound, b.bytes ++ ((play u b).acks h.nonce ++ rx), rest, ?_, ?_, ?_⟩
  · simp only [split, List.append_assoc]
  · simp only [pos, List.length_append, Nat.add_assoc]
  · rw [Charge.whole ok, charge, List.take_append,
      List.take_of_length_le (show (play u b).entries.length ≤ i + 1 by omega),
      show i + 1 - (play u b).entries.length = i - rows.length + 1 by omega]

#print axioms Positions.append

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
