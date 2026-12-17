import FormLang.Architecture.ServiceResidentCustodyLayout
import FormLang.Architecture.ServiceResidentCustodyWindow
import FormLang.Architecture.ServiceResidentCustodyReview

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
/-- Decode precisely the bytes received when this occurrence was published.
The ledger includes the current entry, whether or not the machine will
ever finish sending its answer or receive any byte of its ACK. -/
theorem Live.at_row {b c a z i row} (r : Live b c) (ok : b.run a = some z)
    (hit : (Fence.published c.rows c.legs)[i]? = some row) :
    row.io.rx ≤ Conform.rx c.dst ∧ b.received (Raw.window c.data 0 row.io.rx) ∧
    Charge.ledger (Raw.window c.data 0 row.io.rx) = c.log.take (i+1) := by
  obtain ⟨_,_,_,_,tape,start,_,_,_,receipt⟩ := r.review ok
  obtain ⟨body,input,whereAt⟩ := layout r.path receipt.verified.run receipt.compared
  obtain ⟨bound,bytes,rest,cut,pos,bill⟩ := whereAt hit
  have split : tape.input = (c.header.bytes ++ bytes) ++ rest := by
    rw [input,cut,List.append_assoc]
  have size : row.io.rx = (c.header.bytes ++ bytes).length := by
    rw [List.length_append,pos]
  have agree := receipt.compared
  rw [split] at agree
  rw [exact_rx agree size bound]
  refine ⟨bound, ⟨tape,rest,?_,split⟩,?_⟩
  · rw [(start_iff.mp start).2.1,receipt.verified.forecast]
  · obtain ⟨more,issued⟩ := receipt.issued.issued
    have enough : i+1 ≤ c.log.length := by
      rw [Capture.log, ← published, List.length_map]
      exact (List.getElem?_eq_some_iff.mp hit).choose
    rw [Charge.ledger, readHeader_iff.mpr ⟨r.path.src.valid,rfl⟩]
    exact bill.trans (by rw [issued,List.take_append_of_le_length enough])

#print axioms Live.at_row

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
