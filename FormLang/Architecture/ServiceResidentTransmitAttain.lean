import FormLang.Architecture.ServiceResidentTransmitOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem readyTrail {v : XSt} (code : Code v.m.mem) (small : v.r 5 < 16)
    (ports : Ports v) (i : Nat) (out : List UInt8) (ops : List Traffic.Op)
    (walk : Traffic.Walk (fun _ => 0x20) i (Traffic.send (Answer.record v)) (i+35) true ops)
    (size : ops.length = 35)
    (cost : bill (fun _ => 0x20) i (i+35) true 35 = 489) :
    ∃ t, Trail (fun _ => 0x20) 489 (initial v i out) t ∧ t.pc = 0x11ea31 ∧
      t.reads = i+35 ∧ t.sent = out ++ Answer.record v := by
  obtain ⟨t, a⟩ := execute code small ports walk out
  refine ⟨t, ?_, a.pc, a.reads, ?_⟩
  · simpa only [size, cost] using a.path
  · rw [a.wire, List.take_of_length_le (by simp [size, length])]

theorem fastest {v : XSt} (code : Code v.m.mem) (small : v.r 5 < 16)
    (ports : Ports v) (i : Nat) (out : List UInt8) :
    ∃ t, Trail (fun _ => 0x20) 489 (initial v i out) t ∧ t.pc = 0x11ea31 ∧
      t.reads = i+35 ∧ t.sent = out ++ Answer.record v := by
  obtain ⟨walk, cost⟩ := now v i
  exact readyTrail code small ports i out _ walk (by rw [Traffic.send, List.length_map, length]) cost

theorem first_error {v : XSt} {st : Status} (code : Code v.m.mem) (small : v.r 5 < 16)
    (ports : Ports v) (i : Nat) (out : List UInt8) (r : st i &&& 0x1e ≠ 0) :
    ∃ t, Trail st 8 (initial v i out) t ∧ t.pc = 0x11e77c ∧
      t.reads = i+1 ∧ t.sent = out := by
  obtain ⟨walk, cost⟩ := failed v i r
  obtain ⟨t, a⟩ := execute code small ports walk out
  refine ⟨t, ?_, a.pc, a.reads, ?_⟩
  · simpa only [List.length_nil, cost] using a.path
  · simpa using a.wire

theorem stalled {v : XSt} (code : Code v.m.mem) (small : v.r 5 < 16)
    (ports : Ports v) (i : Nat) (out : List UInt8) :
    ∃ t, Trail (fun _ => 0) 8000003 (initial v i out) t ∧ t.pc = 0x11e77c ∧
      t.reads = i+1000000 ∧ t.sent = out := by
  obtain ⟨walk, cost⟩ := timeout v i
  obtain ⟨t, a⟩ := execute code small ports walk out
  refine ⟨t, ?_, a.pc, a.reads, ?_⟩
  · simpa only [List.length_nil, cost] using a.path
  · simpa using a.wire

#print axioms fastest
#print axioms first_error
#print axioms stalled

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
