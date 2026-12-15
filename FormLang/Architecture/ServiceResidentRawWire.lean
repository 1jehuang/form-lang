import FormLang.Architecture.ServiceResidentRawEcho
import FormLang.Architecture.ServiceResidentAbortExchange

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- Projected traffic ends with the attempted field of the first malformed echo. -/
theorem malformed {h s b wire pre e post bad} (ok : Batch.Valid h s b)
    (w : Abort.Wire h s b wire pre e post bad) (len : 17 ≤ bad.length) :
    let ops := Abort.ops h s b wire
    (∃ tail, b.bytes ++ wire = Traffic.stream false ops ++ tail) ∧
    (∃ a tail, ops = Traffic.Op.idle a :: tail ∧ Traffic.idles tail = 0 ∧ tail.length ≤ 5165) ∧
    ops = Traffic.intake b ++ Traffic.exchange h.nonce pre ++ Traffic.send (e.bytes h.nonce) ++
      Traffic.receive (Traffic.attempted h.nonce e bad) := by
  dsimp only
  have trace : Abort.ops h s b wire = Traffic.intake b ++ Traffic.exchange h.nonce pre ++
      Traffic.send (e.bytes h.nonce) ++ Traffic.receive (Traffic.attempted h.nonce e bad) := by
    simp only [Abort.ops, w.echo, w.refused.stopped, List.append_assoc]
  refine ⟨?_, ?_, trace⟩
  · let n := (Traffic.attempted h.nonce e bad).length
    refine ⟨bad.drop n, ?_⟩
    rw [w.rx, w.echo, show Traffic.attempted h.nonce e bad = bad.take n from
      (attempted w.miss len).2.1, List.append_assoc, List.take_append_drop, List.append_assoc]
  · have cost := w.cost
    have limit := (Traffic.batch_exact ok).limit
    rw [trace, Traffic.intake, List.cons_append, List.cons_append, List.cons_append] at cost ⊢
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [Traffic.idles_append, Traffic.receive_fixed, Traffic.send_fixed,
        (Traffic.exchange_exact h.nonce pre).2.2, Nat.add_zero]
    · rw [List.length_cons] at cost
      omega

theorem ack_room {h s raw b wire} (parsed : readBatch h s raw = some (b,wire))
    (len : 4594 ≤ raw.length) : 17*(play s b).entries.length ≤ wire.length := by
  obtain ⟨ok, rfl⟩ := readBatch_iff.mp parsed
  have bound := (Traffic.batch_exact ok).maxRx
  rw [Traffic.received, List.length_append, Turn.acks,
    (Traffic.entries_length (play s b).entries h.nonce).1] at bound
  rw [List.length_append] at len
  omega

#print axioms malformed
#print axioms ack_room
end FormLang.Architecture.ServiceResident.Raw
