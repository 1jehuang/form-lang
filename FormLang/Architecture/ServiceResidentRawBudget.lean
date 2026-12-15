import FormLang.Architecture.ServiceResidentRawBoundary
import FormLang.Architecture.ServiceResidentPoll

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- Non-idle projected effects before the closing drain. -/
theorem front_bound {ram x f h status bs es s y k i front}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (eq : Boundary h bs s front) :
    front.length - Traffic.idles front ≤ 286 + 5165 * bs.length := by
  obtain ⟨_, _, _, p, _⟩ := c.online
  have limit := (Traffic.session_exact p.close.wire).limit
  have order := Traffic.ordered p.close.wire
  rw [← order.data, eq.close, List.length_append] at limit
  have idle := order.idle
  rw [eq.close, Traffic.idles_append] at idle
  have len : (Abort.drain s).length = 14 := by
    simp [Abort.drain, Traffic.send, Stream.done_length]
  have wait : Traffic.idles (Abort.drain s) = 1 := by
    rw [Abort.drain, Traffic.idles_append, Traffic.send_fixed]
    rfl
  omega

/-- The metered attempt adds at most `cap` non-idle effects, not a time bound. -/
theorem measured {ram x f h status bs es s y k i front ops cap j pass xs}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front)
    (eq : Boundary h bs s front)
    (m : ResidentPoll.Meter status i ops cap j pass xs) :
    (front ++ ops).length - Traffic.idles (front ++ ops) ≤ 286 + 5165 * bs.length + cap := by
  have bound := front_bound c eq
  obtain ⟨a, tail, rfl, short, _⟩ := m.timed
  have idle : Traffic.idles (.idle a :: tail) = Traffic.idles tail + 1 := by
    rfl
  rw [List.length_append, List.length_cons, Traffic.idles_append, idle]
  omega

#print axioms front_bound
#print axioms measured

end FormLang.Architecture.ServiceResident.Raw
