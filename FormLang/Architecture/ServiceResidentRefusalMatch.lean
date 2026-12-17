import FormLang.Architecture.ServiceResidentRefusalLive
import FormLang.Architecture.ServiceResidentEchoFull

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- In the fixed 64-bit projection, ACK polling resumes at the TX cursor. -/
theorem Exchange.matches {origin ram f nonce x e v bank fs st d i r out n z}
    (p : Exchange origin v st d i r out n z) (a : Anchor origin x)
    (s : Transmit.Source ram f nonce x e v bank fs) :
    (∃ u, z = .ack u) ↔
      ServiceResident.Raw.Follows d r (Traffic.receive (e.ack nonce)) ∧
      ∃ j l, Traffic.Walk st i (Traffic.send (Answer.record v)) j true (Traffic.send (Answer.record v)) ∧
        Traffic.Walk st j (Traffic.receive (e.ack nonce)) l true (Traffic.receive (e.ack nonce)) := by
  cases p with
  | short tx _ =>
    constructor
    · rintro ⟨_, h⟩; contradiction
    · rintro ⟨_, _, _, walk, _⟩
      exact Bool.noConfusion (tx.walk.unique walk).2.1
  | refused tx rx _ =>
    constructor
    · rintro ⟨_, h⟩; contradiction
    · rintro ⟨src, j, l, walk, ackWalk⟩
      have h := rx.accepts (ready (publication a s) s tx)
      rw [Echo.ticket, (s.preserves tx.path).2.2.1, tx.reads, (tx.walk.unique walk).1] at h
      exact Bool.noConfusion (h.mpr ⟨src, l, ackWalk⟩)
  | accepted tx rx =>
    constructor
    · intro _
      have h := rx.accepts (ready (publication a s) s tx)
      rw [Echo.ticket, (s.preserves tx.path).2.2.1, tx.reads] at h
      obtain ⟨src, l, ackWalk⟩ := h.mp rfl
      obtain ⟨ops, full, _⟩ := Transmit.sent tx.walk
      rw [full.mp rfl, List.take_length] at ops
      exact ⟨src, _, l, ops ▸ tx.walk, ackWalk⟩
    · exact fun _ => ⟨_, rfl⟩

#print axioms Exchange.matches

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
