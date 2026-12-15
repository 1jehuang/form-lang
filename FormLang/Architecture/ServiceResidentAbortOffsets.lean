import FormLang.Architecture.ServiceResidentTraffic

namespace FormLang.Architecture.ServiceResident.Abort
open Sys.KResident ServiceResidentWitnessElf.Traffic

theorem offsets {nonce : Nat} {e : Entry} {xs : List Op} {op : Op} {ys : List Op}
    (eq : send (e.bytes nonce) ++ receive (e.ack nonce) = xs ++ op::ys) :
    xs.length < 52 ∧ op.transmit = decide (xs.length < 35) ∧ op.waits = false ∧
      ((∃ seen x left, e.bytes nonce = seen ++ x::left ∧ xs = send seen ∧ op = .tx x ∧
          ys = send left ++ receive (e.ack nonce)) ∨
       (∃ seen x left, e.ack nonce = seen ++ x::left ∧
          xs = send (e.bytes nonce) ++ receive seen ∧ op = .rx x ∧ ys = receive left)) := by
  obtain ⟨rx, tx⟩ := e.length nonce
  have total := congrArg List.length eq
  simp only [send, receive, List.length_append, List.length_map, List.length_cons, tx, rx] at total
  refine ⟨by omega, ?_⟩
  have split : (∃ rest, send (e.bytes nonce) = xs ++ op::rest ∧
      ys = rest ++ receive (e.ack nonce)) ∨
      ∃ pre, xs = send (e.bytes nonce) ++ pre ∧ receive (e.ack nonce) = pre ++ op::ys := by
    rcases List.append_eq_append_iff.mp eq with h | ⟨bs, h, k⟩
    · exact .inr h
    cases bs with
    | nil => exact .inr ⟨[], by simpa using h.symm, k.symm⟩
    | cons b rest =>
      obtain ⟨rfl, tail⟩ := List.cons.inj k
      exact .inl ⟨rest, h, tail⟩
  rcases split with ⟨rest, h, tail⟩ | ⟨pre, h, tail⟩
  · obtain ⟨seen, rem, bytes, prefixEq, suffix⟩ := List.map_eq_append_iff.mp h
    obtain ⟨x, left, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp suffix
    have lt : xs.length < 35 := by
      rw [← prefixEq, List.length_map]
      rw [bytes, List.length_append, List.length_cons] at tx
      omega
    exact ⟨(decide_eq_true lt).symm, rfl, .inl ⟨seen, x, left, bytes, prefixEq.symm, rfl, tail⟩⟩
  · obtain ⟨seen, rem, ack, prefixEq, suffix⟩ := List.map_eq_append_iff.mp tail
    obtain ⟨x, left, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp suffix
    have ge : ¬ xs.length < 35 := by
      rw [h, List.length_append, send, List.length_map, tx]
      omega
    exact ⟨(decide_eq_false ge).symm, rfl, .inr ⟨seen, x, left, ack,
      h.trans (congrArg (send (e.bytes nonce) ++ ·) prefixEq.symm), rfl, rfl⟩⟩

end FormLang.Architecture.ServiceResident.Abort
