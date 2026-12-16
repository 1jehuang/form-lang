import FormLang.Architecture.ServiceResidentEnrollChain
import FormLang.Architecture.ServiceResidentSharedSlots
import FormLang.Architecture.ServiceResidentSharedRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Install the effective exterior words over the live register state. During
scrub, the in-progress erase log remains attached to the same backing. -/
def overlay (m : Bytes) (s : S) : S := {s with base := backing m s.base}

def install (m : Bytes) : State → State
  | .prior v => .prior (Nonce.Shared.install m v)
  | .header v => .header (overlay m v)
  | .refusal v w => .refusal (overlay m v) w

def source : State → Bytes
  | .prior v => v.source
  | .header v | .refusal v _ => Prime.image v.base.m.mem

def erased : State → List Nat
  | .prior v => v.erased
  | .header _ => []
  | .refusal _ w => w.stores

def memory (v : State) := Scrub.ram (source v) (erased v)

open Hardware.ServiceDma (Reply)

abbrev Outcome := State × List Reply

/-- Sequential pulses only. Each checked external action consumes the
current RAM, not the original guest or a pre-sorted device trace. -/
def run (x : XSt) (ie : Bool) (st d : Status) : List Pulse → State → Option Outcome
  | [], v => some (v, [])
  | .cpu :: q, v => do run x ie st d q (← stepAt x ie st d v)
  | .io e :: q, v => do
    let z := ServiceResidentDma.run resident [e] (memory v)
    let (u,rs) ← run x ie st d q (install z.1 v)
    return (u,z.2 ++ rs)

def execute (x : XSt) (ie : Bool) (st d : Status) (q : List Pulse) :=
  run x ie st d q (.prior (.prior (.setup (Prime.start x))))

def merge (z : Bytes × List Reply) (v : State) : Outcome := (install z.1 v,z.2)

#print axioms run
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
