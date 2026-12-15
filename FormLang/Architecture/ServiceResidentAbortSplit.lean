import FormLang.Architecture.ServiceResidentTrafficAck

namespace FormLang.Architecture.ServiceResident.Abort
open Sys.KResident

/-- Strip whole matching tickets until the first refusal, including a short echo. -/
theorem split {nonce : Nat} {es : List Entry} {wire : Bytes}
    (failed : ∀ rest, wire ≠ es.flatMap (Entry.ack nonce) ++ rest) :
    ∃ pre e post bad, es = pre ++ e :: post ∧
      wire = pre.flatMap (Entry.ack nonce) ++ bad ∧ ∀ rest, bad ≠ e.ack nonce ++ rest := by
  induction es generalizing wire with
  | nil => exact (failed wire rfl).elim
  | cons x xs ih =>
    by_cases h : ∃ tail, wire = x.ack nonce ++ tail
    · obtain ⟨tail, rfl⟩ := h
      have failTail : ∀ rest, tail ≠ xs.flatMap (Entry.ack nonce) ++ rest := by
        intro rest eq
        apply failed rest
        rw [eq, List.flatMap_cons, List.append_assoc]
      obtain ⟨pre, e, post, bad, rfl, rfl, refusal⟩ := ih failTail
      exact ⟨x :: pre, e, post, bad, rfl, by rw [List.flatMap_cons, List.append_assoc], refusal⟩
    · exact ⟨[], x, xs, wire, rfl, rfl, fun rest eq => h ⟨rest, eq⟩⟩

/-- Two refusals on the same stream agree even when entries repeat. -/
theorem unique {nonce : Nat} {es : List Entry} {wire : Bytes}
    {pre : List Entry} {e : Entry} {post : List Entry} {bad : Bytes}
    {pre' : List Entry} {e' : Entry} {post' : List Entry} {bad' : Bytes}
    (entries : es = pre ++ e :: post) (echo : wire = pre.flatMap (Entry.ack nonce) ++ bad)
    (failed : ∀ rest, bad ≠ e.ack nonce ++ rest)
    (entries' : es = pre' ++ e' :: post') (echo' : wire = pre'.flatMap (Entry.ack nonce) ++ bad')
    (failed' : ∀ rest, bad' ≠ e'.ack nonce ++ rest) :
    pre = pre' ∧ e = e' ∧ post = post' ∧ bad = bad' := by
  subst es wire
  induction pre generalizing pre' with
  | nil =>
    cases pre' with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj entries'
      exact ⟨rfl, rfl, rfl, echo'⟩
    | cons y ys =>
      obtain ⟨rfl, _⟩ := List.cons.inj entries'
      rw [List.flatMap_cons, List.append_assoc] at echo'
      exact (failed _ echo').elim
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc] at echo'
    cases pre' with
    | nil =>
      obtain ⟨rfl, _⟩ := List.cons.inj entries'
      exact (failed' _ echo'.symm).elim
    | cons y ys =>
      obtain ⟨rfl, tail⟩ := List.cons.inj entries'
      rw [List.flatMap_cons, List.append_assoc] at echo'
      obtain ⟨rfl, eq⟩ := ih tail (List.append_cancel_left echo')
      exact ⟨rfl, eq⟩

#print axioms split
#print axioms unique
end FormLang.Architecture.ServiceResident.Abort
