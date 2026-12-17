import FormLang.Architecture.ServiceResidentFulfillSupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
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
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)

variable {st d : Status} {irq : Mask.Supply} {i j r : Nat} {front rest : List Op}

/-- Split the fixed resident projection without rebasing the IRQ supply. -/
theorem Supply.split (a : Supply st d irq i r (front ++ rest) j) :
    ∃ k, Supply st d irq i r front k ∧ Supply st d irq k (r + (stream false front).length) rest j := by
  rcases Enroll.partition a.poll with ⟨bad, _⟩ | ⟨k, zs, first, last, eq⟩
  · cases bad
  have : rest = zs := List.append_cancel_left eq
  subst zs
  obtain ⟨data₁, data₂⟩ := Enroll.split_input a.data
  refine ⟨k, ⟨first, data₁, ?_⟩, ⟨last, data₂, ?_⟩⟩
  · intro pre byte post lo hi cut walk poll
    exact a.wake (post := post ++ rest) (by rw [cut, List.append_assoc, List.cons_append]) walk poll
  · intro pre byte post lo hi cut walk poll
    exact a.wake (post := post) (by rw [cut, List.append_assoc]) (first.append walk) poll

#print axioms Supply.split

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
