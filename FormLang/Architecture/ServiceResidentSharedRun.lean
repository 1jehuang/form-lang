import FormLang.Architecture.ServiceResidentSharedDefs
import FormLang.Architecture.ServiceResidentBusAppend

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

open Hardware.ServiceDma (Reply)

abbrev Result := State × List Reply

/-- A tick runs the ordinary controller instruction on its current packed
slots. A page or device pulse sees the *active* byte image, including any
prior zero stores. The installation law proves all post-event bytes are
present before the next instruction, even after a faulting walk. -/
def run (x : XSt) (ie : Bool) (st d : Status) : List Pulse → State → Option Result
  | [], v => some (v, [])
  | .cpu :: q, v => do run x ie st d q (← stepAt x ie st d v)
  | .io e :: q, v => do
    let z := ServiceResidentDma.run resident [e] v.memory
    let (u,rs) ← run x ie st d q (install z.1 v)
    return (u,z.2 ++ rs)

def execute (x : XSt) (ie : Bool) (st d : Status) (q : List Pulse) :=
  run x ie st d q (.prior (.setup (Prime.start x)))

/-- Reference observation with external actions collected in their original
order. This is not used by the interpreter. -/
def traffic (x : XSt) (q : List Pulse) :=
  ServiceResidentDma.run resident (events q) (Prime.image x.m.mem)

def merge (z : Bytes × List Reply) (v : State) : Result := (install z.1 v, z.2)

#print axioms run
#print axioms execute
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
