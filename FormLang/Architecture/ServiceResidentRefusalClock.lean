import FormLang.Architecture.ServiceResidentRefusalExchange

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- Counted instructions in the resident projection, including recovery on failure. -/
theorem Exchange.bounds {origin v st d i r out n t} (h : Exchange origin v st d i r out n t) :
    773 ≤ n ∧ n ≤ 416020912 ∧
    (∀ z, t = .ack z → 773 ≤ n ∧ n ≤ 416000384) ∧
    (∀ u, t = .post u → 20542 ≤ n ∧ n ≤ 416020912) := by
  cases h with
  | short tx _ =>
    have cost := tx.result.2.2.2.2.2
    simp only [Bool.false_eq_true, ↓reduceIte] at cost
    exact ⟨by omega, by omega, (fun _ e => by cases e), fun _ _ => by omega⟩
  | refused tx rx _ =>
    have cost := tx.result.2.2.2.2.2
    simp only [↓reduceIte] at cost
    have echoCost := rx.plan.refusal.2.2.2.2.2
    exact ⟨by omega, by omega, (fun _ e => by cases e), fun _ _ => by omega⟩
  | accepted tx rx =>
    have cost := tx.result.2.2.2.2.2
    simp only [↓reduceIte] at cost
    have echoCost := rx.plan.time.2.2.2.2
    exact ⟨by omega, by omega, fun _ _ => by omega, fun _ e => by cases e⟩

#print axioms Exchange.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
