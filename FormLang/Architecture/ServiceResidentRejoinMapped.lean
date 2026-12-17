import FormLang.Architecture.ServiceResidentRejoinPool
import FormLang.Architecture.ServiceResidentRejoinMatches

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
variable {pub : XSt}

/-- The actual table image, not a promise of future TLB behavior. -/
theorem pages (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    ServiceResidentPages.Ready resident (bytes pub) := by
  have sp := a.path.regs RSP (by decide) (by decide) (by decide) (by decide)
  rw [Answer.entry_cpu] at sp
  have live : ServiceResidentStage.Ready pub :=
    (clean r).1.transport sp (fun p hp => table a p (by omega))
  exact Controller.source_ready live.source

theorem Link.text (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    (code : ServiceResidentWipe.Scrub.Text (bytes rep.pub)) :
    ServiceResidentWipe.Scrub.Text (bytes pub) := by
  apply Weave.text code (l.pool r a).2.2
  intro p lo hi
  exact ((a.stable a.path.run).2.2 p (by omega) (by omega)).trans
    ((l.same r p (by omega) (by omega) (by omega)).trans
      ((l.work.publish.stable l.work.publish.path.run).2.2 p (by omega) (by omega)).symm)

#print axioms pages
#print axioms Link.text

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
