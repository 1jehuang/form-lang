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

/-- A blocked action exhausts its own allowance in the resident projection. -/
theorem reason {n j : Nat} {ps : List Action} {t : Action}
    (hit : ps[front n j ps]? = some t) :
    (t = .cpu ∧ ticks (ps.take (front n j ps)) = n) ∨
    ∃ irq, t = .irq irq ∧ count (ps.take (front n j ps)) = j := by
  induction ps generalizing n j with
  | nil => simp at hit
  | cons a ps ih =>
    cases a with
    | io dev =>
      simp [front] at hit
      simpa [front, ticks, count] using ih hit
    | cpu =>
      cases n with
      | zero =>
        simp [front] at hit
        exact .inl ⟨hit.symm, rfl⟩
      | succ n =>
        simp [front] at hit
        simpa [front, ticks, count] using ih hit
    | irq irq =>
      cases j with
      | zero =>
        simp [front] at hit
        exact .inr ⟨irq, hit.symm, rfl⟩
      | succ j =>
        simp [front] at hit
        simpa [front, ticks, count] using ih hit

#print axioms reason
end FormLang.Architecture.ServiceResidentWitnessElf.Weave
