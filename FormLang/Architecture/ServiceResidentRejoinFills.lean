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

theorem Link.fills (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y) :
    ServicePilotResetHits.Preserved resident y (ServiceResidentReset.prime y) := by
  have ctx := Weave.context job.call (bytes h.cpu)
  rw [job.entry.entry] at ctx
  have s := l.exit.done.terminal.toSupervisor
  have r := ServicePilotRecurring.retained_at resident_checks ctx l.exit.endpoint l.exit.done
  refine ServicePilotResetHits.fills_preserved ⟨s.live.certified,r.tables,?_⟩ r.psc _
  rw [X86.root,r.cr3]
  exact s.live.activeRoot

#print axioms Link.fills

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
