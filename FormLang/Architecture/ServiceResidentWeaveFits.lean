import FormLang.Architecture.ServiceResidentWeaveBudget

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)

theorem front_le (n j : Nat) (ps : List Action) : front n j ps ≤ ps.length := by
  induction ps generalizing n j with
  | nil => simp [front]
  | cons a ps ih =>
    cases a with
    | cpu => cases n <;> simp [front, ih]
    | irq => cases j <;> simp [front, ih]
    | io => simp [front, ih]

theorem front_iff {n j k : Nat} {ps : List Action} (le : k ≤ ps.length) :
    Fits n j (ps.take k) ↔ k ≤ front n j ps := by
  induction ps generalizing n j k with
  | nil => simp [Fits, ticks, count, front, Nat.eq_zero_of_le_zero le]
  | cons a ps ih =>
    cases k with
    | zero => simp [Fits, ticks, count]
    | succ k =>
      have bound : k ≤ ps.length := Nat.le_of_succ_le_succ le
      cases a with
      | cpu => cases n <;> simp [front, Fits, ticks, count, ← ih bound]
      | irq => cases j <;> simp [front, Fits, ticks, count, ← ih bound]
      | io => simp [front, Fits, ticks, count, ← ih bound]

#print axioms front_le
#print axioms front_iff

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
