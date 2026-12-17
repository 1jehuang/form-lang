import FormLang.Architecture.ServiceResidentRenewEnding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem scheduled_io {nonce ops d} {e : Entry} {a : Transmit.Slot}
    (eq : ops = a.ops nonce e ++ Traffic.advance e.number ++ farewell e.number)
    (f : ServiceResident.Raw.Follows d 0 ops) :
    d (Echo.cursor a+17) = 0 ∧ d (Echo.cursor a+17+1) = 0 ∧
    Traffic.stream true ops = a.out ++ e.bytes nonce ++ Notify.payload e.number ++ Sys.KResident.done e.number ∧
    (Traffic.stream false ops).length = Echo.cursor a+19 := by
  subst ops
  have rx : Traffic.stream false (farewell e.number) = [0, 0] := by
    change [0, 0] ++ Traffic.stream false (Traffic.send (Sys.KResident.done e.number)) = _
    rw [Traffic.send_stream]
    rfl
  have tx : Traffic.stream true (farewell e.number) = Sys.KResident.done e.number := by
    change Traffic.stream true (Traffic.send (Sys.KResident.done e.number)) = _
    rw [Traffic.send_stream]
    rfl
  have len : (Traffic.stream false (a.ops nonce e ++ Traffic.advance e.number)).length =
      Echo.cursor a + 17 := by
    simp only [Transmit.Slot.ops, Echo.cursor, Traffic.advance, Traffic.stream_append,
      Traffic.send_stream, Traffic.receive_stream, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.length_append, (e.length nonce).1]
  have mask := (Enroll.split_input f).2
  rw [Nat.zero_add, len, ServiceResident.Raw.Follows, rx] at mask
  change [0, 0] = [d (Echo.cursor a+17), d (Echo.cursor a+17+1)] at mask
  obtain ⟨lo, rest⟩ := List.cons.inj mask
  refine ⟨lo.symm, (List.cons.inj rest).1.symm, ?_, ?_⟩
  · simp only [Traffic.stream_append, tx, Transmit.Slot.ops, Transmit.Slot.out,
      Traffic.advance, Notify.payload, Traffic.send_stream, Traffic.receive_stream,
      ↓reduceIte, List.append_nil]
  · rw [Traffic.stream_append, List.length_append, len, rx]
    rfl

#print axioms scheduled_io
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
