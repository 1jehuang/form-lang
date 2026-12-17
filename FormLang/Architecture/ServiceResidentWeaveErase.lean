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

/-- In the resident projection, removing device actions preserves both the
accepted control prefix and the first blocked action, if any. -/
theorem erase (n j : Nat) (ps : List Action) :
    control (ps.take (front n j ps)) = (control ps).take (front n j (control ps)) ∧
    ps[front n j ps]? = (control ps)[front n j (control ps)]? := by
  induction ps generalizing n j with
  | nil => simp [front, control]
  | cons p ps ih =>
    cases p with
    | io _ => simpa [front, control] using ih n j
    | cpu =>
      cases n with
      | zero => simp [front, control]
      | succ n => simpa [front, control] using ih n j
    | irq _ =>
      cases j with
      | zero => simp [front, control]
      | succ j => simpa [front, control] using ih n j

#print axioms erase

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
