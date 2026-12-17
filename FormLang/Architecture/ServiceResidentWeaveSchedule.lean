import FormLang.Architecture.ServiceResidentWeaveClock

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

variable {n : Nat}

private def core : Pattern n → List Action
  | .quiet => List.replicate n .cpu
  | .once a i _ => List.replicate i .cpu ++ (.irq a :: List.replicate (n-i) .cpu)
  | .twice a d i j _ => List.replicate i .cpu ++ (.irq a ::
      (List.replicate j .cpu ++ (.irq d :: List.replicate (n-(i+j)) .cpu)))

private theorem cpuBlock (k i : Nat) : ticks (List.replicate k .cpu) = k ∧
    log i (List.replicate k .cpu) = [] ∧ requests (List.replicate k .cpu) = [] := by
  induction k generalizing i with
  | zero => simp [ticks, log, requests]
  | succ k ih => simp [List.replicate_succ, ticks, log, requests, ih (i+1)]

private theorem ioBlock (xs : List (Hardware.ServiceDma.Request reserved)) (i : Nat) :
    ticks (xs.map Action.io) = 0 ∧ log i (xs.map Action.io) = [] ∧
    requests (xs.map Action.io) = xs := by
  induction xs <;> simp_all [ticks, log, requests]

theorem schedule (r : Pattern n) (xs ys : List (Hardware.ServiceDma.Request reserved)) :
    ∃ ps, ticks ps = n ∧ log 0 ps = Interrupt.events r ∧ requests ps = xs ++ ys := by
  refine ⟨xs.map Action.io ++ core r ++ ys.map Action.io, ?_⟩
  cases r <;> simp [core, Interrupt.events, ticks_append, log_append, requests_append,
    ticks, log, requests, fun k => cpuBlock k 0, fun xs => ioBlock xs 0,
    fun k i => (cpuBlock k i).2.1, fun xs i => (ioBlock xs i).2.1] <;> omega

#print axioms schedule

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
