import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows window window_length)

theorem accept {st d v ws i r j} (src : Follows d r (Traffic.receive (record v ws)))
    (p : Traffic.Walk st i (Traffic.receive (record v ws)) j true (Traffic.receive (record v ws))) :
    ∃ n, Plan st d v ws i r j (r+width ws) true n := by
  induction ws generalizing i r with
  | nil => cases p; exact ⟨6, .done _ _⟩
  | cons w ws ih =>
    change Follows d r (Traffic.receive (w.want v ++ record v ws)) at src
    obtain ⟨first, rest⟩ := Submit.field_split src
    rw [Field.length] at rest
    have tape : w.want v = window d r w.size := by
      simpa only [Follows, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte,
        Field.length] using first
    have cut : Traffic.receive (record v (w::ws)) =
        Traffic.receive (w.want v) ++ Traffic.receive (record v ws) := List.map_append
    rw [cut] at p
    rcases Enroll.partition p with ⟨bad, _⟩ | ⟨h, zs, front, back, eq⟩
    · contradiction
    obtain rfl := List.append_cancel_left eq
    obtain ⟨bs, n, _, charge⟩ := priced w.reader front
    have part : Part w st d i r h true (w.want v) n := by
      unfold Part
      rw [← tape]
      rw [charge.full] at charge
      exact charge
    obtain ⟨k, tail⟩ := ih rest back
    change ∃ n, Plan st d v (w::ws) i r j (r+(w.size+width ws)) true n
    rw [← Nat.add_assoc]
    exact ⟨_, .move part tail⟩

#print axioms accept

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
