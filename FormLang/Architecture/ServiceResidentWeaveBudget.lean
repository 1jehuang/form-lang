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
/-- Pure reference frontier: instructions left before RET, and the number
of *continuing* IRQs still available. DMA consumes neither allowance. -/
def front : Nat → Nat → List Action → Nat
  | _, _, [] => 0
  | 0, _, .cpu :: _ => 0
  | n+1, j, .cpu :: ps => front n j ps + 1
  | _, 0, .irq _ :: _ => 0
  | n, j+1, .irq _ :: ps => front n j ps + 1
  | n, j, .io _ :: ps => front n j ps + 1

/-- Separate the projected stop from any real-machine instruction time. -/
def Fits (n j : Nat) (ps : List Action) : Prop := ticks ps ≤ n ∧ count ps ≤ j

/-- Removing device actions keeps just the order relevant for choosing
whether the first blocked transition is the tail RET or the third tick. -/
def control : List Action → List Action
  | [] => []
  | .io _ :: ps => control ps
  | t :: ps => t :: control ps

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
