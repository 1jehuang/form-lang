import FormLang.Architecture.ServiceResidentRefill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

/-- The live slots of the fixed 64-bit resident projection. -/
def snapshot (i n : Nat) (bank : Bank) : State :=
  ⟨i, n, (List.range 16).map fun p => (p, bank p)⟩

theorem account (i n : Nat) (bank : Bank) {p : Nat} (lt : p < 16) :
    Sys.KResident.bank (snapshot i n bank).accounts p = bank p := by
  have lookup (xs : List Nat) (mem : p ∈ xs) :
      (xs.map fun q => (q, bank q)).lookup p = some (bank p) := by
    induction xs with
    | nil => contradiction
    | cons q qs ih =>
      by_cases h : p = q
      · subst q
        simp
      · simp [List.lookup, beq_eq_false_iff_ne.mpr h, ih ((List.mem_cons.mp mem).resolve_left h)]
  exact congrArg (fun a => Option.getD a ⟨0, 0⟩) (lookup _ (List.mem_range.mpr lt))

#print axioms account

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
