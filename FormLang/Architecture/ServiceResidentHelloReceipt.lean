import FormLang.Architecture.ServiceResidentRawProjection
import FormLang.Architecture.ServiceResidentAbortWork

namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServiceResident.Raw
open ServicePilotWirePoll (Status)
open Traffic (Op Walk)

private theorem beforeIdle {bs : List UInt8} {rest xs a tail}
    (eq : Traffic.send bs ++ rest = xs ++ Op.idle a :: tail) :
    ∃ zs, xs = Traffic.send bs ++ zs := by
  induction bs generalizing xs with
  | nil => exact ⟨xs, rfl⟩
  | cons b bs ih =>
    cases xs with
    | nil => cases (List.cons.inj eq).1
    | cons x xs =>
      obtain ⟨rfl, e⟩ := List.cons.inj eq
      obtain ⟨zs, rfl⟩ := ih e
      exact ⟨zs, rfl⟩

private theorem passed {status : Status} {i j : Nat} {pre rest xs : List Op}
    (w : Walk status i (pre ++ rest) j true xs) :
    ∃ k, Walk status i pre k true pre ∧ k ≤ j ∧ ∃ zs, xs = pre ++ zs := by
  induction pre generalizing i xs with
  | nil =>
    obtain ⟨_,_,_,eq,_⟩ := ServiceResident.Abort.cost w
    exact ⟨i, .done _, by omega, xs, rfl⟩
  | cons op pre ih =>
    rw [List.cons_append] at w
    cases w with
    | move poll next =>
      obtain ⟨k, front, le, zs, rfl⟩ := ih next
      exact ⟨k, .move poll front, le, zs, rfl⟩

/-- The projected greeting either completes before any later traffic or its
failed poll ends the receipt. No progress of subsequent polls is required. -/
theorem receipt {ram x f status d limit j xs tag}
    (r : ServiceResident.Raw.Receipt ram x f status d limit j xs tag) :
    ∃ k pass ys, Traffic.Walk status 0 (Traffic.send "FORM16\n".toUTF8.toList) k pass ys ∧ k ≤ j ∧
      ((pass = true ∧ ys = (Traffic.send "FORM16\n".toUTF8.toList) ∧ ∃ zs, xs = ys ++ zs) ∨
       (pass = false ∧ k = j ∧ ys = xs ∧ tag = .rejected)) := by
  obtain ⟨ops, t, start, seen⟩ := r.result.planned
  have initial : ∃ rest, ops = (Traffic.send "FORM16\n".toUTF8.toList) ++ rest := by
    cases start with
    | bad => exact ⟨_, rfl⟩
    | good => simp only [Traffic.startup, List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨rest, rfl⟩ := initial
  rcases seen with ⟨pass, w, endTag⟩ | ⟨_, w, _, a, tail, eq⟩
  · cases pass with
    | false =>
      rcases ServiceResident.Abort.first w with fail | ⟨k, zs, front, later, eq⟩
      · exact ⟨j, false, xs, fail, Nat.le_refl _, .inr ⟨rfl, rfl, rfl, endTag⟩⟩
      · obtain ⟨_,_,_,time,_⟩ := ServiceResident.Abort.cost later
        exact ⟨k, true, _, front, by omega, .inl ⟨rfl, rfl, zs, eq⟩⟩
    | true =>
      obtain ⟨k, front, le, suffix⟩ := passed w
      exact ⟨k, true, _, front, le, .inl ⟨rfl, rfl, suffix⟩⟩
  · obtain ⟨zs, rfl⟩ := beforeIdle eq
    obtain ⟨k, front, le, suffix⟩ := passed w
    exact ⟨k, true, _, front, le, .inl ⟨rfl, rfl, suffix⟩⟩

#print axioms receipt
end FormLang.Architecture.ServiceResidentWitnessElf.Hello
