import FormLang.Architecture.ServiceResidentRejoinLink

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
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}
variable {f : Controller.Inputs} {nonce : Nat} {ref : XSt}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

theorem Link.low (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (p : Nat) (lo : 0x100000 ≤ p) (hi : p < 0x101000) : y.m.mem p = rep.target.cpu.m.mem p := by
  obtain ⟨_, _, path⟩ := l.path
  have ctx := Weave.context job.call (bytes h.cpu)
  rw [job.entry.entry] at ctx
  exact (ServiceResidentWipe.Scrub.at_low resident_checks ctx
    l.exit.endpoint l.exit.done p hi).trans
      ((path.low (Weave.Live.of_visit job) p lo hi).trans (Weave.start_low job p hi))

theorem object {a b : Nat → Nat} (obj : Reclaim.Object a)
    (keep : ∀ p, 0x100000 ≤ p → p < 0x101000 → b p = a p) : Reclaim.Object b := by
  refine Eq.trans ?_ obj
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [keep _ (by omega) (by omega)]

#print axioms Link.low
#print axioms object

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
