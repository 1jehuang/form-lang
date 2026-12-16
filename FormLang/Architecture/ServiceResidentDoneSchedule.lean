import FormLang.Architecture.ServiceResidentDoneWire
import FormLang.Architecture.ServiceResidentEnrollStream

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- The resident projection consumes the header and stop mask and sends the full empty receipt. -/
theorem Reply.wire {ram x h s st d f n j t}
    (r : Reply x st d f s n j true (Traffic.send (done 0)) t)
    (a : Enroll.Started ram x st d h s) :
    t.reads = j ∧ t.rx = (Traffic.stream false (Traffic.schedule h [])).length ∧
    t.sent = Traffic.stream true (Traffic.schedule h []) := by
  refine ⟨r.cursor, ?_⟩
  have stop : Traffic.rounds h h.start [] = [.idle 0, .rx 0] ++ Traffic.send (done 0) := rfl
  have bytes : (Traffic.send (done 0)).map Traffic.Op.byte = done 0 := by
    simp [Traffic.send, Function.comp_def, Traffic.Op.byte]
  rw [r.rx, a.rx, r.sent, a.tx, bytes]
  simp only [Traffic.schedule, Traffic.startup, stop, Traffic.stream_append,
    Traffic.receive_stream, Traffic.send_stream, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.nil_append, List.length_append]
  exact ⟨rfl, rfl⟩

#print axioms Reply.wire

end FormLang.Architecture.ServiceResidentWitnessElf.Done
