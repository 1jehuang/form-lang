import FormLang.Architecture.ServiceResidentAdvanceTable
import FormLang.Architecture.ServiceResidentAdvanceLive
import FormLang.Architecture.ServiceResidentAdvanceFrame
import FormLang.Architecture.ServiceResidentAdvanceDifferent
import FormLang.Architecture.ServiceResidentEchoOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- One successor per hit, ending each nonempty batch with its own miss.
The first probe in a new batch is never a successor in the previous one. -/
def successors (cs : List Call) (last : Call) := (cs ++ [last]).tail

def upcoming (rs : List Round) := rs.flatMap fun r => successors r.hits r.last

def remaining (x : XSt) (e : Entry) := Scheduler.unmark (x.r 13) e.frame.owner

def Next (c : Call) : List Entry → Prop
  | [] => c.output.regs 20 = 0
  | d::_ => c.output.regs 20 = 1 ∧ c.owner = d.frame.owner

def Serial (e : Entry) : List Entry → Prop
  | [] => True
  | d::_ => d.number = e.number+1 ∧ d.number < 2^64

/-- The logical predecessor of a following paid or skipped row is described
only at the finite set of account words in the earlier admission state. -/
def Funding (x : XSt) (e : Entry) : List Entry → Prop
  | [] => True
  | d::_ => ∃ s t, Admission.Holds s (Admission.issue x e.frame.owner) ∧
    Sys.KServiceSession.Step s d.frame d.response t ∧ d.post = t d.frame.owner

/-- The state here is the issued row's post-guard CPU. No equality with
a later CPU is needed. In particular the TLB and caches may differ. -/
structure Ticket (x : XSt) (e : Entry) (c : Call) (gs : List Entry) : Prop where
  owner : e.frame.owner < 16
  mask : x.r 13 < 2^16
  table : Scheduler.Table x (Sys.Kernel.rec e.frame.owner) (remaining x e)
  waiting : Intake.Pending x (e.frame :: gs.map Entry.frame)
  call : Invocation 16 64 (Sys.Kernel.rec e.frame.owner) (maskFlag (remaining x e)) c
  next : Next c gs
  serial : Serial e gs
  words : Issue.Words x
  funded : Funding x e gs

inductive Agenda : List Entry → List XSt → List Call → Prop where
  | nil : Agenda [] [] []
  | cons {e es x xs c cs gs} (a : Ticket x e c gs) (suffix : ∃ tail, es = gs ++ tail)
      (rest : Agenda es xs cs) : Agenda (e::es) (x::xs) (c::cs)

#print axioms Ticket
#print axioms Agenda

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
