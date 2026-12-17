import FormLang.Architecture.ServiceResidentBurstFactor
import FormLang.Architecture.ServiceResidentBurstAppend
import FormLang.Architecture.ServiceResidentBurstClock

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
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a : Mark}

theorem overrun (pre : Sound cl a) (ps : List Action) (lt : n < a.index + ticks ps)
    (m : Bytes) : run ps a.pc (put m a.cpu) = none := by
  have bound := pre.1.capped (show Interrupt.drive 0 a.pc a.cpu = some (a.pc,a.cpu) from rfl)
  obtain ⟨ls, rs, rfl, count⟩ := split (ps := ps) (k := n - a.index) (by omega)
  obtain ⟨h, path, idx⟩ := (span pre.1 (ticks ls)).mpr (by omega)
  have loc := (pre.line path).1
  have prefixRun := factor pre path ls (by omega) m
  simp only [join, prefixRun, Option.bind_eq_bind, Option.bind, run, step _ loc,
    limited loc (by omega), Option.map_none]

theorem blocked (pre : Sound cl a) (ps : List Action) :
    run ps a.pc a.cpu = none ↔ n < a.index + ticks ps := by
  constructor
  · intro fail
    apply Nat.lt_of_not_ge
    intro lt
    obtain ⟨h, path, idx⟩ := (span pre.1 (ticks ps)).mpr (by omega)
    have ok := live pre path ps (by omega)
    rw [fail] at ok
    contradiction
  · intro lt
    simpa only [put_self] using overrun pre ps lt (bytes a.cpu)

#print axioms overrun
#print axioms blocked

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
