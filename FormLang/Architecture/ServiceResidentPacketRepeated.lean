import FormLang.Architecture.ServiceResidentPacketOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KServiceSession Sys.KResident

private theorem ingestCode {x : XSt} {fs : List Frame} (c : Code x.m.mem)
    (fits : ∀ g ∈ fs, g.owner < 16 ∧ g.packet.length ≤ 268) :
    Code (Intake.ingest x fs).m.mem := by
  induction fs generalizing x with
  | nil => exact c
  | cons g gs ih =>
    obtain ⟨hi, hs⟩ := fits g (by simp)
    have row := ServiceResidentPacked.placed x g.owner g.packet hi hs
    apply ih (x := ServiceResidentPacked.place x g.owner g.packet)
    · exact c.keep fun a lo _ => row.keep.frame a (by omega)
    · exact fun f hf => fits f (List.mem_cons_of_mem _ hf)

theorem receive {x : XSt} {h s b} (c : Code x.m.mem) (ok : Sys.KResident.Batch.Valid h s b) :
    Code (Controller.intake x b).m.mem := by
  apply Code.frame _ (Scheduler.activate_frame (Intake.receive x b) b.mask)
  apply ingestCode (fs := b.submitted) c
  intro g hg
  obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp hg
  have id : pair.1 ∈ owners b.mask := ok.ids ▸ List.mem_map_of_mem mem
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, ok.sizes pair mem⟩

theorem following {ram f h s x bs rs es z a k}
    (p : Gate.Following ram f h s x bs rs es z a k) (c : Code x.m.mem) :
    (∃ xs, Each (Origin ram f h.nonce) es xs) ∧ Code z.m.mem := by
  induction p with
  | stop _ => exact ⟨⟨[], .nil⟩, c⟩
  | turn ok serving _ ih =>
    obtain ⟨⟨_, first⟩, mid⟩ := schedule serving (receive c ok)
    obtain ⟨⟨_, rest⟩, last⟩ := ih mid
    exact ⟨⟨_, first.append rest⟩, last⟩

#print axioms receive
#print axioms following

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
