import FormLang.Architecture.ServiceResidentAdvanceChoose
import FormLang.Architecture.ServiceResidentAdvanceVacant
import FormLang.Architecture.ServiceResidentAdvancePlan
import FormLang.Architecture.ServiceResidentAdvanceFirst
import FormLang.Architecture.ServiceResidentAdvanceTailSafe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- Landing point of the next selector. On exhaustion the marker has
not yet been sent. On a hit the packet has not yet been parsed. -/
def finish (gs : List Entry) (y : XSt) : State := match gs with
  | [] => .caller ⟨0x11eb26,y⟩
  | _::_ => .gate ⟨0x11e5ad,y⟩

def ticks (c : Call) : List Entry → Nat
  | [] => 286
  | _::_ => 43+16*c.probes

def site : List Entry → Scheduler.Site
  | [] => .idle
  | _::_ => .probe

def branch (w y : XSt) (ptr m : Nat) (c : Call) : List Entry → Prop
  | [] => Vacant w y ptr m c
  | _::_ => Chosen w y m c

theorem cpu (gs : List Entry) (y : XSt) : (finish gs y).cpu = y := by cases gs <;> rfl

theorem terminal (gs : List Entry) (y : XSt) : Terminal (finish gs y) := by
  cases gs with
  | nil => exact Or.inl rfl
  | cons => exact Or.inr rfl

/-- One continuation of the actual ACK state. The certificate retains
the caller frame and the link to the exact next scheduler invocation. -/
structure Passage (origin x : XSt) (e : Entry) (c : Call) (gs : List Entry)
    (z : Echo.S) (y : XSt) : Prop where
  source : Ticket x e c gs
  before : Refusal.Armed origin (Echo.machine z)
  mapped : Scheduler.Mapped (Scheduler.spill (site gs) (Echo.machine z))
  result : branch (Echo.machine z) y (Sys.Kernel.rec e.frame.owner) (remaining x e) c gs
  route : Route (ticks c gs) (start z) (finish gs y)
  frame : Scheduler.Frame (Echo.machine z) y
  armed : Refusal.Armed origin y
  ports : Transmit.Ports y

#print axioms cpu
#print axioms terminal
#print axioms Passage

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
