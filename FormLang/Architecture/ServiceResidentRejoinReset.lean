import FormLang.Architecture.ServiceResidentRejoinComparison
import FormLang.Architecture.ServiceResidentRejoinStageView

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

/-- The ordinary 4,126-step resident reset starts at the *actual* return
from INT 129. The proof-side context need not agree on exterior RAM with
the machine at admission, and is not run again as a guest. -/
theorem Link.reset (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y) : ∃ t, Reset rep q h y t := by
  obtain ⟨r,nine⟩ := l.charged
  have entry := handoff (bytes h.cpu) r l.jump.call
  obtain ⟨_,run⟩ := job.entry.uninterrupted
  obtain ⟨_,base⟩ := ServicePilotNormal.start resident_checks entry.input (f i).scratch
  have ctx := Weave.context job.call (bytes h.cpu)
  rw [job.entry.entry] at ctx
  obtain ⟨ep,done⟩ := comparison l.jump.call.call.input.stack run.start base ctx
    l.exit.endpoint l.exit.done
  exact ServiceResidentReset.at_endpoint (ready _ r) entry nine base ep done

#print axioms Link.reset

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
