import FormLang.Architecture.ServiceResidentAdvanceWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open ServiceResident.Raw (Follows)

/-- Receive tape splice in the fixed 64-bit resident projection. -/
theorem data {a nonce st j ops e d w} (old : Transmit.Slot.Valid a nonce st j ops e)
    (raw : Follows d 0 ops) (ack : Follows w (Echo.cursor a) (Traffic.receive (e.ack nonce)))
    (l k : Nat) : Follows (graft (Echo.cursor a) d w) 0 ((amend a l k).ops nonce e) := by
  obtain ⟨rest, rfl, _⟩ := old.post
  have front := (Enroll.split_input raw).1
  unfold Transmit.Slot.ops at front
  have tx := (Enroll.split_input front).1
  refine Follows.append (tx.same ?_) ?_
  · intro q hq
    simp only [Traffic.stream_append, Traffic.send_stream, Bool.false_eq_true, ↓reduceIte,
      List.append_nil] at hq
    rw [Nat.zero_add]
    exact ite_eq_left hq
  · simp only [Traffic.stream_append, Traffic.send_stream, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, Nat.zero_add]
    exact ack.same fun q _ => fresh (Nat.le_add_right _ q)

#print axioms data
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
