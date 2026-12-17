import FormLang.Architecture.ServiceResidentRejoinFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open ServicePilotKeptMasked (Masked)

private theorem masked_reserved {p : Nat} (hp : Masked p) : reserved p := by
  unfold Masked at hp
  unfold reserved
  omega

theorem raw_same (m : Bytes) (x y : XSt) : raw y (put m x).m.mem = raw y x.m.mem := by
  suffices eq : ServicePilotTrapLink.unview y.m.mem (put m x).m.mem =
      ServicePilotTrapLink.unview y.m.mem x.m.mem by
    unfold raw
    rw [eq]
  funext p
  unfold ServicePilotTrapLink.unview
  by_cases hp : Masked p
  · rw [word m x (masked_reserved hp)]
  · simp only [ite_eq_right hp]

theorem raw_outside (x y : XSt) : Outside y (raw y x.m.mem) := by
  intro p hp
  exact ServicePilotRestoreRaw.off y x.m.mem (fun h => hp (masked_reserved h))

#print axioms raw_same
#print axioms raw_outside

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
