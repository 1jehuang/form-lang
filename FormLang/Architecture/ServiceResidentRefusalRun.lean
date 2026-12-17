import FormLang.Architecture.ServiceResidentRefusalDefs
import FormLang.Architecture.ServiceResidentRefusalPack

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
/-- A single instruction clock from reply entry to either the successful
ACK branch or the refusal OUT. Carry both absolute cursors and all bytes
already sent through the two instructions of the common failure edge. -/
inductive State where
  | send (r : Nat) (s : Transmit.S)
  | ack (s : Echo.S)
  | fault (i r : Nat) (out : List UInt8) (s : Gate.S)
  | post (s : Done.State)

def send (r : Nat) (s : Transmit.S) : State :=
  if s.pc = 0x11e77c then .fault s.reads r s.sent ⟨s.pc,Transmit.machine s⟩
  else if s.pc = 0x11ea31 then .ack (Echo.initial (Transmit.machine s) s.reads r s.sent)
  else .send r s

def ack (s : Echo.S) : State :=
  if s.pc = 0x11e77c then .fault s.reads s.rx s.sent ⟨s.pc,Echo.machine s⟩
  else .ack s

def fault (ie : Bool) (i r : Nat) (out : List UInt8) (s : Gate.S) : State :=
  if s.pc = 0x11e450 then .post (Done.hand ie (entry s.cpu i r out))
  else .fault i r out s

def start (v : XSt) (i r : Nat) (out : List UInt8) : State :=
  .send r (Transmit.initial v i out)

def step (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) :
    State → Option State
  | .send r s => (Transmit.step st s).map (send r)
  | .ack s => (Echo.step st d s).map ack
  | .fault i r out s => (Reclaim.step s).map (fault ie i r out)
  | .post s => (Done.stepAt origin ie st d irq s).map State.post

def run (origin : XSt) (ie : Bool) (st d : Status) (irq : Mask.Supply) :
    Nat → State → Option State
  | 0, s => some s
  | n+1, s => do run origin ie st d irq n (← step origin ie st d irq s)

def Terminal : State → Prop
  | .ack s => s.pc = 0x11e541 ∨ s.pc = 0x11eb05
  | .post s => Done.Terminal s
  | _ => False

#print axioms step
#print axioms run

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
