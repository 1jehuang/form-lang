import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Keep all live registers, including a pending AL value and the actual
return value. Only the exterior aligned words come from the device view. -/
def install (m : Bytes) : State → State
  | .before v => .before (Enroll.Fabric.install m v)
  | .active s => .active (overlay m s)
  | .scrub s w => .scrub (overlay m s) w

/-- Reuse the enrollment RAM view, not its controller or its semantics.
The same backwards erase log represents either code at the common RET. -/
def backingState : State → Enroll.State
  | .before v => v
  | .active s => .header s
  | .scrub s w => .refusal s w

def source (v : State) : Bytes := Enroll.Fabric.source (backingState v)
def erased (v : State) := Enroll.Fabric.erased (backingState v)
def memory (v : State) := Enroll.Fabric.memory (backingState v)

abbrev ReplyLog := State × List Hardware.ServiceDma.Reply

/-- One CPU tick (including an atomic supervisor idle excursion), or one
whole checked DMA request or page walk. No rescheduling inside a pulse. -/
def run (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : List Pulse → State → Option ReplyLog
  | [], v => some (v, [])
  | .cpu :: q, v => do run x ie st d f q (← stepAt x ie st d f v)
  | .io e :: q, v => do
    let z := ServiceResidentDma.run resident [e] (memory v)
    let (u,rs) ← run x ie st d f q (install z.1 v)
    return (u,z.2 ++ rs)

def beginAt (x : XSt) : State := .before (.prior (.prior (.setup (Prime.start x))))

def execute (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (q : List Pulse) :=
  run x ie st d f q (beginAt x)

def merge (z : Bytes × List Hardware.ServiceDma.Reply) (v : State) : ReplyLog := (install z.1 v,z.2)

#print axioms run
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
