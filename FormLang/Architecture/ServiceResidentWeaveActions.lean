import FormLang.Architecture.ServiceResidentWeaveState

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
/-- One user instruction, one checked device transaction, or one IRQ0.
A timer saves the current guest, runs the continuing handler and restores
it before the next action. Device requests do not interleave inside a gate. -/
inductive Action where
  | cpu
  | io (r : Hardware.ServiceDma.Request reserved)
  | irq (t : Tick)

def ticks : List Action → Nat
  | [] => 0
  | .cpu :: ps => ticks ps + 1
  | _ :: ps => ticks ps

def count : List Action → Nat
  | [] => 0
  | .irq _ :: ps => count ps + 1
  | _ :: ps => count ps

def requests : List Action → List (Hardware.ServiceDma.Request reserved)
  | [] => []
  | .io r :: ps => r :: requests ps
  | _ :: ps => requests ps

/-- Absolute instruction offsets. Repeated positions are intentional. -/
def log (i : Nat) : List Action → List (Nat × Tick)
  | [] => []
  | .cpu :: ps => log (i+1) ps
  | .io _ :: ps => log i ps
  | .irq t :: ps => (i,t) :: log i ps

/-- No post-dispatch or reference CPU is supplied to the instruction or
transaction. Switch checks the saved frame, dispatch, live load and IRET.
Expiration is a terminal alternative, not a continuing step. -/
inductive Step (ram : Bytes) (s : ServicePilotHistory.Setup) :
    Mark → Action → Mark → List Hardware.ServiceDma.Reply → Prop where
  | cpu {a : Mark} {p y} (run : Interrupt.drive 1 a.pc a.cpu = some (p,y)) :
      Step ram s a .cpu {a with pc := p, cpu := y, index := a.index+1} []
  | io (a : Mark) (r) : Step ram s a (.io r)
      (paint (Hardware.ServiceDma.step r (bytes a.cpu)).1 a)
      [(Hardware.ServiceDma.step r (bytes a.cpu)).2]
  | irq {a : Mark} {t left y v} (paid : left+1 = a.credit) (cont : 0 < left)
      (sw : Switch ram s t a.restore a.pc a.cpu left y v) :
      Step ram s a (.irq t) ⟨v,a.pc,y,a.index,left⟩ []

inductive Play (ram : Bytes) (s : ServicePilotHistory.Setup) :
    Mark → List Action → Mark → List Hardware.ServiceDma.Reply → Prop where
  | nil (a) : Play ram s a [] a []
  | cons {a t h ds ps e es} (step : Step ram s a t h ds) (tail : Play ram s h ps e es) :
      Play ram s a (t :: ps) e (ds ++ es)

#print axioms log
#print axioms Step
#print axioms Play

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
