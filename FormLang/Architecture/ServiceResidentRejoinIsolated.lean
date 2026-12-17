import FormLang.Architecture.ServiceResidentRejoinInvariant
import FormLang.Architecture.ServiceResidentRejoinPending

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

private theorem sanitized (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Controller.Sanitized ram item rep.pending
      (Controller.publish (resumed rep t) item.frame.owner) := by
  have atEnd := l.kept r a a.path.run
  have rest := l.popped r
  refine ⟨?_, atEnd.2.1.transport (fun p _ => congrFun a.memory.symm p), rest.1, rest.2⟩
  intro p lo hi
  rw [Scrub.Low.byte, ← a.memory]
  exact atEnd.1 p lo hi

/-- All prefixes, including the three cuts between the last byte clear
and the counter increment. No conclusion about unsent UART traffic. -/
theorem Link.isolated (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Answer.Isolated ram nonce rep.after rep.pending (resumed rep t) item := by
  intro k s cut
  obtain ⟨stage,fresh,bank,boot⟩ := l.kept r a cut
  exact ⟨stage,fresh,bank,boot,a.other cut,a.early (sanitized l r a) cut⟩

theorem Link.ready (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Controller.Sanitized ram item rep.pending pub ∧ Admission.Holds rep.after pub :=
  ⟨a.sanitized (sanitized l r a),(l.kept r a a.path.run).2.2.1⟩

#print axioms Link.isolated
#print axioms Link.ready

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
