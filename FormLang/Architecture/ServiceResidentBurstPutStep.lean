import FormLang.Architecture.ServiceResidentBurstReplace
import FormLang.Architecture.ServiceResidentBurstIo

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

theorem applied (m : Bytes) (x : XSt) (r : Hardware.ServiceDma.Request reserved) :
    let d := Hardware.ServiceDma.step r (bytes (put m x))
    let e := Hardware.ServiceDma.step r m
    put d.1 (put m x) = put e.1 x ∧ d.2 = e.2 := by
  intro d e
  obtain ⟨same, replies⟩ := devices m x r
  exact ⟨(twice d.1 m x).trans (agree same x), replies⟩

theorem restored {x : XSt} {m : Bytes} (h : Alike (bytes x) m) : put m x = x := by
  rw [agree h x, put_self]

#print axioms applied
#print axioms restored
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
