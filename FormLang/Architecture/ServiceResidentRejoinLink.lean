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
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}
variable {f : Controller.Inputs} {nonce : Nat} {ref : XSt}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

/-- The admitted call and the actual mixed retirement refer to one
occurrence. The old result is a reference for the expected reply, not the
machine fed to the second reset. -/
structure Link (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (nonce : Nat) (x : XSt) (item : Entry) (ref : XSt)
    (job : Visit ram (f i) q rep.target.cpu out n u z next o v w) (h : Mark) (y : XSt) : Prop where
  work : Resume.Work ram f nonce i x item rep
  jump : Resume.Jump ram (f i) x item rep q out ref n
  path : ∃ ps ds, Weave.Play ram (f i).setup (Interrupt.start (f i).setup rep.target.cpu q u) ps h ds
  exit : Weave.Exit (rep := rep) ram pulses answers nonce item job h y

theorem Link.charged (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y) :
    ServiceResidentStage.Ready rep.charged ∧ rep.charged.r 9 = 0 :=
  ⟨l.work.settled.entered.2.1,(l.work.settled.issue.paid q l.jump.paid).2.1⟩

/-- Use the original caller only to put the page-table representation back. -/
def resumed (rep : Resume.Report) (t : XSt) : XSt := raw t rep.target.cpu.m.mem

abbrev Reset (rep : Resume.Report) (q : Request) (h : Mark) (y t : XSt) :=
  ServiceResidentReset.Complete q (put (bytes h.cpu) rep.charged)
    (put (bytes h.cpu) rep.target.cpu) y t

#print axioms Link.charged

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
