import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem Agenda.append {es xs cs gs ys ds} (a : Agenda es xs cs) (b : Agenda gs ys ds) :
    Agenda (es ++ gs) (xs ++ ys) (cs ++ ds) := by
  induction a with
  | nil => exact b
  | cons ticket suffix _ ih =>
    obtain ⟨tail, eq⟩ := suffix
    exact .cons ticket ⟨tail ++ gs, by rw [eq]; exact List.append_assoc _ _ _⟩ ih

theorem Agenda.atIndex {es xs cs} {i : Nat} {e} (a : Agenda es xs cs)
    (row : es[i]? = some e) :
    ∃ x c gs tail, xs[i]? = some x ∧ cs[i]? = some c ∧
      es.drop (i+1) = gs ++ tail ∧ Ticket x e c gs := by
  induction a generalizing i with
  | nil => simp at row
  | cons ticket suffix _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at row
      subst e
      obtain ⟨tail, eq⟩ := suffix
      exact ⟨_, _, _, tail, rfl, rfl, eq, ticket⟩
    | succ i => exact ih (i := i) row

#print axioms Agenda.append
#print axioms Agenda.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
