import FormLang.Architecture.ServiceResidentDecline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
/-- The first packet sites are disjoint from the header, mask, and DONE
instructions. No external pulse or supplied phase boundary triggers a
handoff. The probe PC is a stop, not a packet instruction. -/
def packet (pc : Nat) := Submit.site pc ∨ pc = 0x11ec40
instance (pc : Nat) : Decidable (packet pc) := by unfold packet Submit.site; infer_instance

def step (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : State → Option State
  | .active s => if packet s.pc then (Submit.step st d s).map State.active
                 else Done.stepAt x ie st d f (.active s)
  | v => Done.stepAt x ie st d f v

def cpu (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do cpu x ie st d f n (← step x ie st d f s)

def launch (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n : Nat) :=
  cpu x ie st d f n (Done.Bus.beginAt x)

/-- A single ordered schedule, from the reached scheduler CALL setup,
through either the first probe entry or the terminal OUT. -/
def run (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) :
    List Pulse → State → Option Done.Bus.ReplyLog
  | [], v => some (v, [])
  | .cpu :: q, v => do run x ie st d f q (← step x ie st d f v)
  | .io e :: q, v => do
    let z := ServiceResidentDma.run resident [e] (memory v)
    let (u,rs) ← run x ie st d f q (install z.1 v)
    return (u,z.2 ++ rs)

def execute (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (q : List Pulse) :=
  run x ie st d f q (Done.Bus.beginAt x)

def Terminal : State → Prop
  | .active s => s.pc = 0x11ec40
  | v => Done.Terminal v

#print axioms step
#print axioms launch
#print axioms execute
#print axioms Terminal

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
