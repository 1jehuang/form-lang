import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows window window_length)

theorem Plan.accepted {st d v ws i r j l n} (p : Plan st d v ws i r j l true n) :
    l = r + width ws ∧ Follows d r (Traffic.receive (record v ws)) ∧
    Traffic.Walk st i (Traffic.receive (record v ws)) j true (Traffic.receive (record v ws)) := by
  generalize he : true = pass at p
  induction p with
  | done => exact ⟨rfl, rfl, .done _⟩
  | stop => contradiction
  | @move w ws i r h j l pass n k a _ ih =>
    obtain ⟨len, src, walk⟩ := ih he
    have front := window_src d r w.size
    have step := Charge.walk a
    rw [← Charge.full a] at front step
    have both := front.append (b := Traffic.receive (record v ws)) (by
      simpa [Traffic.receive_stream, Field.length] using src)
    refine ⟨by simpa [width, Nat.add_assoc] using len, ?_, ?_⟩
    · simpa only [record, List.flatMap_cons, Traffic.receive, List.map_append] using both
    · simpa only [record, List.flatMap_cons, Traffic.receive, List.map_append] using step.append walk

#print axioms Plan.accepted

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
