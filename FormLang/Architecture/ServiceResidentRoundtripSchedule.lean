import FormLang.Architecture.ServiceResidentRoundtripSession

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe

variable {i j k : Nat} {xs : List Leg} {a : Leg}

theorem locate (lt : k < (xs.map Leg.cost).sum) :
    ∃ (i : Nat) (a : Leg) (j : Nat), xs[i]? = some a ∧
      k = ((xs.take i).map Leg.cost).sum + j ∧ j < a.cost := by
  induction xs generalizing k with
  | nil => simp at lt
  | cons x xs ih =>
    by_cases h : k < x.cost
    · exact ⟨0, x, k, rfl, by simp, h⟩
    simp only [List.map_cons, List.sum_cons] at lt
    obtain ⟨i, a, j, ha, eq, hj⟩ := ih (k := k - x.cost) (by omega)
    refine ⟨i + 1, a, j, ?_, ?_, hj⟩
    · simpa using ha
    · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

theorem separate {b : Leg} (hi : xs[i]? = some a) (hj : xs[j]? = some b) (lt : i < j) :
    ((xs.take i).map Leg.cost).sum + a.cost ≤ ((xs.take j).map Leg.cost).sum := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        simp at hi
        subst x
        simp
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi hj
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using
          Nat.add_le_add_left (ih hi hj (Nat.lt_of_succ_lt_succ lt)) x.cost

#print axioms locate
#print axioms separate

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
