import FormLang.Architecture.ServiceResidentBurstDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Hardware.ServiceDma (Reply)

/-- One Invoke instruction or one checked request. Page-table traffic
from a CPU operand is part of that instruction. Timer gates are separate.
A request need not succeed and may cross a reservation boundary. -/
inductive Action where
  | cpu
  | io (r : Hardware.ServiceDma.Request reserved)

def ticks : List Action → Nat
  | [] => 0
  | .cpu :: ps => ticks ps + 1
  | .io _ :: ps => ticks ps

def requests : List Action → List (Hardware.ServiceDma.Request reserved)
  | [] => []
  | .cpu :: ps => requests ps
  | .io r :: ps => r :: requests ps

abbrev Result := Nat × XSt × List Reply

/-- Use live memory for both the decoded instruction and the request.
There is no simulated quiet CPU, saved copy or future trace input. -/
def run : List Action → Nat → XSt → Option Result
  | [], pc, x => some (pc,x,[])
  | .cpu :: ps, pc, x => do
    let (q,y) ← Interrupt.drive 1 pc x
    run ps q y
  | .io r :: ps, pc, x => do
    let (m,ans) := Hardware.ServiceDma.step r (bytes x)
    let (p,y,rs) ← run ps pc (put m x)
    return (p,y,ans :: rs)

#print axioms run

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
