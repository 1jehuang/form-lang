import FormLang.Architecture.ServiceResidentTransmitSent
import FormLang.Architecture.ServiceResidentTransmitUnique

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- In the fixed resident projection, failure stops the schedule without
agreement on any sample from the response onward. -/
theorem Sent.refused {ram f nonce st j ops x e a v bank fs t st' k ys u}
    (s : Sent ram f nonce st j ops x e a v bank fs t)
    (agree : ∀ n, n < a.first → st' n = st n)
    (bad : Outcome v st' a.first a.out k false ys u) :
    Traffic.Walk st' 0 ops k false (a.before ++ ys) ∧
    u.sent = Traffic.stream true (a.before ++ ys) ∧ ys.length < 35 ∧
    u.pc = 0x11e77c ∧ (∀ stop tx, ¬ Traffic.Walk st' 0 ops stop true tx) := by
  have pre := ServiceResident.Abort.causal (t := st') s.slot.pre (fun n _ => agree n)
  have tx := bad.walk
  rw [s.origin.record] at tx
  obtain ⟨rest, split, _⟩ := s.slot.post
  have walk : Traffic.Walk st' 0 ops k false (a.before ++ ys) := by
    simp only [split, Slot.ops, List.append_assoc]
    exact pre.append (tx.cut _)
  refine ⟨walk, ?_, ?_, bad.pc, fun _ _ ok => Bool.false_ne_true (walk.unique ok).2.1⟩
  · have wire := congrArg (Traffic.stream true) (sent bad.walk).1
    simp only [Traffic.send_stream, ↓reduceIte] at wire
    rw [Traffic.stream_append, wire, bad.wire]
    rfl
  · exact Nat.lt_of_le_of_ne bad.result.1 (fun eq => Bool.false_ne_true (bad.result.2.1.mpr eq))

#print axioms Sent.refused
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
