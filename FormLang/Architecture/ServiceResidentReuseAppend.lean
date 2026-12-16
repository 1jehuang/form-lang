import FormLang.Architecture.ServiceResidentReusePlan

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

theorem count_append (ps qs : List Part) : count (ps ++ qs) = count ps + count qs := by
  induction ps with
  | nil => simp [count]
  | cons p ps ih =>
    cases p <;> simp only [List.cons_append, count, ih, Nat.add_right_comm (count ps) 1]

theorem history_append (env : Nat → Plan) (i : Nat) (ps qs : List Part) :
    history env i (ps ++ qs) = history env i ps ++ history env (i + count ps) qs := by
  induction ps generalizing i with
  | nil => simp [history, count]
  | cons p ps ih =>
    cases p <;> simp only [List.cons_append, history, count, ih, List.append_assoc,
      Nat.add_assoc, Nat.add_comm 1 (count ps)]

/-- Only actions in the half-open interval of consumed boot indices matter. -/
theorem fixed {env env2 : Nat → Plan} (i : Nat) (ps : List Part)
    (same : ∀ j, i ≤ j → j < i + count ps → (env j).actions = (env2 j).actions) :
    history env i ps = history env2 i ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | gap _ => exact ih i same
    | boot _ =>
      simp only [count] at same
      rw [history, history, same i (Nat.le_refl i) (by omega)]
      exact congrArg _ (ih (i + 1) (fun j lo hi => same j (by omega) (by omega)))

#print axioms count_append
#print axioms history_append
#print axioms fixed

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
