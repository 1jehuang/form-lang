import FormLang.Architecture.ServiceResidentMaskChecked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

def rest (h : Header) (b : Batch) (bs : List Batch) :=
  Traffic.exchange h.nonce (play h.start b).entries ++
  Traffic.advance (play h.start b).after.count ++ Traffic.rounds h (play h.start b).after bs

/-- Cut the successful projected walk after the first batch's packet bytes. -/
theorem split {h b bs st i j}
    (w : Traffic.Walk st i (Mask.remainder h (b :: bs)) j true (Mask.remainder h (b :: bs))) :
    ∃ k, Traffic.Walk st i (Traffic.receive (b.packets.flatMap fun p => putPacket p.2)) k true
      (Traffic.receive (b.packets.flatMap fun p => putPacket p.2)) ∧
      Traffic.Walk st k (rest h b bs) j true (rest h b bs) := by
  have schedule : Mask.remainder h (b :: bs) =
      Traffic.receive (b.packets.flatMap fun p => putPacket p.2) ++ rest h b bs := by
    simp only [Mask.remainder, Traffic.rounds, Traffic.turn, rest, List.append_assoc]
    rfl
  rw [schedule] at w
  rcases Enroll.partition w with ⟨bad, _⟩ | ⟨k, zs, front, back, eq⟩
  · contradiction
  · obtain rfl := List.append_cancel_left eq
    exact ⟨k, front, back⟩

#print axioms split

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
