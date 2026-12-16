import FormLang.Architecture.ServiceResidentSubmitRun
import FormLang.Architecture.ServiceResidentInterleaveDefs
import FormLang.Architecture.ServiceResidentFabricSlots

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- A pulse is either one projected instruction or one complete checked
device request/page walk. The CPU reads the current overlaid word map. -/
def mixed (st d : Status) : List Pulse → S → Option (S × List Hardware.ServiceDma.Reply)
  | [], s => some (s,[])
  | .cpu :: q, s => do mixed st d q (← step st d s)
  | .io e :: q, s => do
    let z := ServiceResidentDma.run resident [e] (Prime.image s.base.m.mem)
    let (u,rs) ← mixed st d q (overlay z.1 s)
    return (u,z.2 ++ rs)

def merge (z : BootByteWalk.Bytes × List Hardware.ServiceDma.Reply) (v : S) := (overlay z.1 v,z.2)

theorem twice (m n : BootByteWalk.Bytes) (s : S) : overlay m (overlay n s) = overlay m s :=
  Enroll.State.header.inj (Enroll.Fabric.twice m n (.header s))

theorem absorb (c n : BootByteWalk.Bytes) (s : S) : overlay (Nonce.Shared.blend c n) s = overlay n s :=
  Enroll.State.header.inj (Enroll.Fabric.absorb c n (.header s))

theorem image (m : BootByteWalk.Bytes) (s : S) :
    Prime.image (overlay m s).base.m.mem = Nonce.Shared.blend (Prime.image s.base.m.mem) m :=
  Nonce.Shared.image m _

#print axioms mixed
#print axioms twice
#print axioms absorb
#print axioms image

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
