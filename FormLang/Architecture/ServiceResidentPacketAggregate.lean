import FormLang.Architecture.ServiceResidentPacketOrigin
import FormLang.Architecture.ServiceResidentPacketPriceBound

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)

theorem tally {ram f h s x bs rs es z a k} (r : Gate.Following ram f h s x bs rs es z a k) :
    (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) := by
  induction r with
  | stop _ => rfl
  | turn _ served _ ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, served.billed.1, ih]

/-- Scheduler, guards and packet checks in the fixed 64-bit resident projection.
These instruction counts do not assert elapsed time or C reachability. -/
theorem aggregate {ram f h y b bs es u z k} (g : Gate.Across ram f h y b bs es u z k) :
    ∃ rs, Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) rs (Sys.Kernel.rec u.cursor) ∧
      (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) ∧
      350*(b::bs).length ≤ Gate.price rs + bill es ∧
      Gate.price rs + bill es ≤ 1607*(b::bs).length := by
  obtain ⟨r,rs,_,_,_,_,tr,entries,_,first,later,_,lo,hi,_⟩ := g
  have owners : ((r::rs).flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) := by
    rw [entries, List.flatMap_cons, List.map_append, List.map_append, first.billed.1, tally later]
  refine ⟨_,tr,owners,?_⟩
  have count := congrArg List.length owners
  have rep := tr.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  simp only [List.length_map] at count service scans
  have packet := Packet.bounds es
  omega

#print axioms tally
#print axioms aggregate

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
