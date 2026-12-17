import FormLang.Architecture.ServiceResidentRejoinReady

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

theorem Link.idle (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : (resumed rep t).m.mem 0x113000 = 0 := by
  have ctx := Weave.context job.call (bytes h.cpu)
  rw [job.entry.entry] at ctx
  refine (clean r).2.2.2.2.trans ((ServicePilotPeerIdle.at_endpoint resident_checks ctx
    l.exit.endpoint l.exit.done).trans ?_)
  obtain ⟨_, _, path⟩ := l.path
  have live := path.live (Weave.Live.of_visit job)
  obtain ⟨a, m, pre, rfl⟩ := live.witness
  change a.cpu.m.mem 0x113000 = 0
  cases pre.1 with
  | first _ _ seg => exact (ServicePilotTickOperand.peer job.call seg).trans live.idle
  | afterTick point => exact point.matched.sync.idle

#print axioms Link.idle

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
