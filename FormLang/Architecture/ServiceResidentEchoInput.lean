import FormLang.Architecture.ServiceResidentTransmit

/-! A single receive tape in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open ServiceResident.Raw (Follows window)

def cursor (a : Transmit.Slot) := (Traffic.stream false a.before).length

theorem offered {a nonce st j ops e d} (p : Transmit.Slot.Valid a nonce st j ops e)
    (f : Follows d 0 ops) : Follows d (cursor a) (Traffic.receive (e.ack nonce)) ∧
    window d (cursor a) 17 = e.ack nonce ∧
    (Traffic.stream false (a.ops nonce e)).length = cursor a + 17 := by
  obtain ⟨rest, rfl, _⟩ := p.post
  have prefixOps := (Enroll.split_input f).1
  unfold Transmit.Slot.ops at prefixOps
  have ack := (Enroll.split_input prefixOps).2
  simp only [Traffic.stream_append, Traffic.send_stream, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, Nat.zero_add] at ack
  refine ⟨ack, ?_, ?_⟩
  · unfold Follows at ack
    simp only [Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte, (e.length nonce).1] at ack
    exact ack.symm
  · simp only [Transmit.Slot.ops, cursor, Traffic.stream_append, Traffic.send_stream,
      Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.length_append, (e.length nonce).1]

theorem offered_trace {h b bs} {t : Sys.KResident.Stream.Trace} {u}
    (run : Sys.KResident.Session t.input t.output h (b::bs) t.entries u) (tail : Status) :
    Follows (ServiceResident.Grant.offered t.input tail) 0 (Traffic.schedule h (b::bs)) := by
  rw [Follows, (Traffic.ordered run).rx]
  apply List.ext_getElem
  · rw [ServiceResident.Raw.window_length]
  · intro k hk _
    simp [window, ServiceResident.Grant.offered, List.getElem?_eq_getElem hk]

#print axioms offered
#print axioms offered_trace
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
