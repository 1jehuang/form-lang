import FormLang.Architecture.ServiceResidentRestartReplies
import FormLang.Architecture.ServiceResidentRestartExact

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident
open Sys.KService (Response)
open Sys.KReservation (settled)
open Sys.KServiceRecovery (Job Run World Event Nonrollback grants reply Action attempt put)
open Sys.KResident.Rate (Record)

def finished : Event → Option (Job × Response)
  | (_, .finish j r _) => some (j,r)
  | _ => none

private theorem grants_cons (i : Nat) (e : Action) (es : List Event) :
    grants i ((i, e) :: es) = e.approval.toList ++ grants i es := by
  change (if i = i then e.approval.toList else []) ++ grants i es = _
  rw [ite_eq_left rfl]

private def unissued (j : Job) : List Event :=
  let d : Sys.KReservation.State := ⟨j.after, j.a, j.after⟩
  [(j.f.owner, .prepare j), (j.f.owner, .commit), (j.f.owner, .restart d d), (j.f.owner, .recover)]

private theorem silent (j : Job) {w : World} (start : w j.f.owner = .idle (settled j.a)) :
    ∃ v, Run w (unissued j) v ∧ v j.f.owner = .idle (settled j.after) := by
  let d : Sys.KReservation.State := ⟨j.after, j.a, j.after⟩
  refine ⟨_, .cons start (.prepare j) (.cons (by simp [put]) (.commit j)
    (.cons (by simp [put]) (.restart _ (.committed j) d)
      (.cons (by simp [put]) (.recover _ (s := d) (.inr rfl)) (.nil _)))), ?_⟩
  simp [put, d]

private def abandoned (j : Job) : List Event :=
  [(j.f.owner, .prepare j), (j.f.owner, .commit), (j.f.owner, .grant j), (j.f.owner, .error j)]

private theorem abandon (j : Job) {w : World} (start : w j.f.owner = .idle (settled j.a)) :
    ∃ v, Run w (abandoned j) v ∧ v j.f.owner = .idle (settled j.after) := by
  refine ⟨_, .cons start (.prepare j) (.cons (by simp [put]) (.commit j)
    (.cons (by simp [put]) (.grant j) (.cons (by simp [put]) (.error j) (.nil _)))), ?_⟩
  simp [put]

/-- Selection controls finishes in the principal's projection, while `send`
controls only delivery. This makes no authentication or physical claim. -/
theorem select {p a xs z} {js : List Job} (tr : Rate.Trace p a xs z)
    (taken : js.Sublist (xs.filterMap granted)) (send : Job → Bool) {w : World}
    (start : w p = .idle (settled a.account)) :
    ∃ ev u, Run w ev u ∧ Nonrollback p ev ∧ u p = .idle (settled z.account) ∧
      grants p ev = xs.filterMap Record.approval ∧
      ev.filterMap finished = js.map (fun j => (j,answer j)) ∧
      ev.filterMap reply = (js.filter send).map (fun j => (p,answer j)) := by
  induction tr generalizing js w with
  | nil =>
    cases taken
    exact ⟨[], w, .nil _, by simp [Nonrollback], start, rfl, rfl, rfl⟩
  | @cons _ _ _ xs _ head _ ih =>
    cases head with
    | reject => exact ih taken start
    | reopen _ matched => cases matched.elim id id; exact ih taken start
    | paid j _ issued =>
      cases issued with
      | false =>
        obtain ⟨_, front, ready⟩ := silent j start
        obtain ⟨_, u, rest, keep, last, paid, done, sent⟩ := ih taken ready
        refine ⟨_, u, front.append rest, ?_, last, ?_, done, sent⟩
        · simpa [Nonrollback, unissued, Action.Nonrollback] using keep
        · simpa [unissued, grants_cons, Action.approval, List.filterMap_cons, Record.approval] using paid
      | true =>
        change js.Sublist (j :: xs.filterMap granted) at taken
        cases taken with
        | cons _ sub =>
          obtain ⟨_, front, ready⟩ := abandon j start
          obtain ⟨_, u, rest, keep, last, paid, done, sent⟩ := ih sub ready
          refine ⟨_, u, front.append rest, ?_, last, ?_, done, sent⟩
          · simpa [Nonrollback, abandoned, Action.Nonrollback] using keep
          · simp [abandoned, grants_cons, Action.approval, paid, Record.approval]
        | cons_cons _ sub =>
          have front := Sys.KServiceRecovery.granted j start (call j) (send j)
          obtain ⟨_, u, rest, keep, last, paid, done, sent⟩ :=
            ih sub (w := put w j.f.owner (.idle (settled j.after))) (by simp [put])
          refine ⟨_, u, front.append rest, ?_, last, ?_, ?_, ?_⟩
          · simpa [Nonrollback, attempt, Action.Nonrollback] using keep
          · simp [attempt, grants_cons, Action.approval, paid, Record.approval]
          · exact congrArg (List.cons (j, answer j)) done
          · cases h : send j <;> simp [attempt, h, reply, sent, List.filterMap_cons]

#print axioms select
end FormLang.Architecture.ServiceResident.Grant.Restart
