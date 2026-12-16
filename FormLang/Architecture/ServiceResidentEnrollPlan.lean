import FormLang.Architecture.ServiceResidentEnrollRoute
import FormLang.Architecture.ServiceResidentEnrollInput
import FormLang.Architecture.ServiceResidentNonceReport

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident.Raw Traffic

-- Polling depends on direction, not on the planned input bytes.
private theorem replay {st i k a b} (p : Walk st i (receive a) k true (receive a))
    (len : a.length = b.length) : Walk st i (receive b) k true (receive b) := by
  induction a generalizing i b with
  | nil =>
    obtain rfl : b = [] := List.eq_nil_of_length_eq_zero len.symm
    exact p
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      cases p with
      | move poll rest => exact .move poll (ih rest (Nat.succ.inj len))

private theorem word {d n} (src : Follows d 0 (receive (putLE 8 n))) (fit : n < 2^64) :
    getLE 8 (ServiceResident.Raw.window d 0 8) = some (n, []) := by
  have eq : putLE 8 n = ServiceResident.Raw.window d 0 8 := by
    simpa [Follows, receive_stream, putLE_length] using src
  rw [← eq, ← List.append_nil (putLE 8 n)]
  exact getLE_putLE 8 n [] fit

/-- Cut the fixed 64-bit resident projection at the observed nonce and enrollment boundary. -/
theorem plan {ram x f st d limit j xs tag i k n} (r : Receipt ram x f st d limit j xs tag)
    (sent : Walk st 0 (send Hello.bytes) i true (send Hello.bytes))
    (take : Walk st i (receive (putLE 8 n)) k true (receive (putLE 8 n)))
    (src : Follows d 0 (receive (putLE 8 n))) (fit : n < 2^64) (nz : n ≠ 0) :
    ∃ h stop pass ys, good h ∧ h.nonce = n ∧ Walk st k (payload h) stop pass ys ∧
      Follows d 8 ys ∧ stop ≤ j ∧
      (∃ tail, xs = send Hello.bytes ++ receive (putLE 8 n) ++ ys ++ tail) ∧
      (pass = false ∨ h.enabled = 0 → stop = j ∧
        xs = send Hello.bytes ++ receive (putLE 8 n) ++ ys ∧ tag = .rejected) := by
  obtain ⟨m, rest, ok, bound, path, reject, header⟩ := route r
  rcases partition path with ⟨_, fail⟩ | ⟨u, moved, front, next, eq⟩
  · exact Bool.noConfusion (sent.unique fail).2.1
  obtain rfl := (front.unique sent).1
  have recv := replay (b := putLE 8 m) take (by rw [putLE_length, putLE_length])
  rcases partition next with ⟨_, fail⟩ | ⟨v, suffix, read, later, e⟩
  · exact Bool.noConfusion (recv.unique fail).2.1
  obtain rfl := (read.unique recv).1
  rw [e] at eq
  have input := r.input
  rw [eq] at input
  have body : Follows d 0 (receive (putLE 8 m) ++ suffix) := by
    simpa [send_stream] using (split_input input).2
  obtain ⟨bytes, remaining⟩ := split_input body
  have same := (word bytes bound).symm.trans (word src fit)
  obtain rfl : m = n := (Prod.mk.inj (Option.some.inj same)).1
  have follows : Follows d 8 suffix := by
    simpa [receive_stream, putLE_length] using remaining
  obtain ⟨h, zs, valid, nonce, rfl, disabled⟩ := header nz
  rcases partition later with ⟨bad, fail⟩ | ⟨stop, tail, done, final, rfl⟩
  · rw [← List.append_assoc] at eq
    exact ⟨h, j, false, suffix, valid, nonce, fail, follows, Nat.le_refl _, ⟨[], by simpa using eq⟩,
      fun _ => ⟨rfl, eq, reject bad⟩⟩
  · obtain ⟨_, _, _, time, _⟩ := ServiceResident.Abort.cost final
    refine ⟨h, stop, true, payload h, valid, nonce, done, (split_input follows).1,
      by omega, ⟨tail, by simpa only [List.append_assoc] using eq⟩, ?_⟩
    intro bad
    obtain ⟨rfl, rejected⟩ := disabled (bad.resolve_left (by decide))
    cases final
    exact ⟨rfl, by simpa [List.append_assoc] using eq, rejected⟩

#print axioms plan
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
