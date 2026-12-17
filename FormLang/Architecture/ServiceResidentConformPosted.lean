import FormLang.Architecture.ServiceResidentConformLedger
import FormLang.Architecture.ServiceResidentConformAppend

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
open ServiceResident.Grant
open Sys.KResident (History owned)
open Sys.KResident.Review (Book view Exchange)
open Sys.KServiceRecovery (Job price)

/-- The same paid records cover every issued prefix of the fixed 64-bit projection. -/
theorem lanes {h m xs u n bs plan actual dst} (v : Verified h m xs u n bs plan)
    (p : Bound plan.input plan.output plan.entries actual dst) (i : Nat) :
    ∃ records, AllPaid records ∧ Lane h bs i (view m i) records (view n i) ∧
      Posting i (view m i) records (view n i) actual ∧
      (∀ k, Posting i (view m i) records (view n i) (actual.take k)) ∧
      (∀ t z, dst = .exit true t z →
        Matched (view m i).account (owned i actual) (records.filterMap granted)) := by
  obtain ⟨records, lane, paid, frames⟩ := v.paid i
  refine ⟨records, paid, lane, posted lane v.run p.issued, ?_, ?_⟩
  · intro k
    obtain ⟨later, eq⟩ := p.issued
    exact posted lane v.run ⟨actual.drop k ++ later, by
      rw [eq, ← List.append_assoc, List.take_append_drop]⟩
  · intro t z success
    rw [← (p.complete success).1]
    exact lane.matched v.run frames

#print axioms lanes
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
