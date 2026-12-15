import FormLang.Architecture.ServiceResidentAbortWire
import FormLang.Architecture.ServiceResidentTraffic

namespace FormLang.Architecture.ServiceResident.Abort
open Sys.KResident ServiceResidentWitnessElf

/-- A proper ticket prefix has at most sixteen bytes. Only a failed nonce
comparison could stop the reader before the end of that prefix. -/
theorem partial_ack {nonce : Nat} {e : Entry} {seen : Bytes} {x : UInt8} {left : Bytes}
    (eq : e.ack nonce = seen ++ x :: left) :
    Traffic.attempted nonce e seen = seen ∧ ∀ rest, seen ≠ e.ack nonce ++ rest := by
  have len := (e.length nonce).1
  have short := congrArg List.length eq
  rw [len, List.length_append, List.length_cons] at short
  constructor
  · unfold Traffic.attempted
    split
    · rename_i mismatch
      by_cases full : 8 ≤ seen.length
      · have first := congrArg (List.take 8) eq
        rw [List.take_append_of_le_length full, Entry.ack, ticket, List.append_assoc,
          List.take_left' (putLE_length ..)] at first
        simp [first] at mismatch
      · exact List.take_of_length_le (by omega)
    · split <;> exact List.take_of_length_le (by omega)
  · intro rest same
    have size := congrArg List.length same
    rw [List.length_append, len] at size
    omega

/-- Once a missing byte causes refusal, the aborted operations coincide
with the successful poll prefix up to (but not including) that byte. -/
theorem capture {h s b pre e post seen x left} (ok : Batch.Valid h s b)
    (atEntry : (play s b).entries = pre ++ e::post) (eq : e.ack h.nonce = seen ++ x::left) :
    Wire h s b (pre.flatMap (Entry.ack h.nonce) ++ seen) pre e post seen ∧
    ops h s b (pre.flatMap (Entry.ack h.nonce) ++ seen) = Traffic.toAck h b pre e seen := by
  obtain ⟨reads, miss⟩ := partial_ack eq
  let wire := pre.flatMap (Entry.ack h.nonce) ++ seen
  have parsed : readBatch h s (b.bytes ++ wire) = some (b, wire) := readBatch_iff.mpr ⟨ok,rfl⟩
  have fail : readTurn h s (b.bytes ++ wire) = none := by
    rw [readTurn, parsed]
    have empty : consume ((play s b).acks h.nonce) wire = none := by
      cases c : consume ((play s b).acks h.nonce) wire with
      | none => rfl
      | some rest =>
        have bad := consume_iff.mp c
        rw [Turn.acks, atEntry, List.flatMap_append, List.flatMap_cons,
          List.append_assoc, List.append_assoc] at bad
        exact (miss _ (List.append_cancel_left bad)).elim
    simp [empty]
  obtain ⟨_,_,_,_,w⟩ := (wire_iff parsed).mp fail
  obtain ⟨rfl,rfl,rfl,rfl⟩ := Abort.unique w.entries w.echo w.miss atEntry rfl miss
  refine ⟨w, ?_⟩
  simp only [ops, w.refused.stopped, reads, Traffic.toAck, List.append_assoc]

#print axioms partial_ack
#print axioms capture
end FormLang.Architecture.ServiceResident.Abort
