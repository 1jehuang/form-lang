import FormLang.Architecture.ServiceResidentIssueWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KResident
open Sys.KServiceSession

private theorem ingestWords {x : XSt} {fs : List Frame} (w : Words x)
    (fits : ∀ g ∈ fs, g.owner < 16 ∧ g.packet.length ≤ 268) :
    Words (Intake.ingest x fs) := by
  induction fs generalizing x with
  | nil => exact w
  | cons g gs ih =>
    obtain ⟨hi, hs⟩ := fits g (by simp)
    have row := ServiceResidentPacked.placed x g.owner g.packet hi hs
    apply ih (x := ServiceResidentPacked.place x g.owner g.packet)
    · exact w.keep fun a lo _ => row.keep.frame a (by omega)
    · exact fun f hf => fits f (List.mem_cons_of_mem _ hf)

theorem Words.intake {x h s b} (w : Words x) (ok : Sys.KResident.Batch.Valid h s b) :
    Words (Controller.intake x b) := by
  apply Words.frame _ (Scheduler.activate_frame (Intake.receive x b) b.mask)
  apply ingestWords (fs := b.submitted) w
  intro g hg
  obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp hg
  have id : pair.1 ∈ owners b.mask := ok.ids ▸ List.mem_map_of_mem mem
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, ok.sizes pair mem⟩

#print axioms Words.intake

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
