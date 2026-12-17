import FormLang.Architecture.ServiceResidentRejoinFront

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

/-- For a fixed guest result, the resident exit, reset and publication are unique. -/
theorem Link.unique (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {y' t' pub' : XSt}
    (l' : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y')
    (r' : Reset rep q h y' t') (a' : Answer.Publication (resumed rep t') item pub') :
    y = y' ∧ t = t' ∧ pub = pub' := by
  cases Weave.unique_result l.exit.done l'.exit.done
  have eq := Option.some.inj ((l.live r).path.drive.symm.trans (l'.live r').path.drive)
  injection eq with ht
  subst t'
  exact ⟨rfl, rfl, congrArg (·.cpu) (Option.some.inj (a.path.run.symm.trans a'.path.run))⟩

#print axioms Link.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
