import FormLang.Architecture.ServiceResidentRejoinPool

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

theorem Link.spills (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin} (saved : Prologue.Saved origin x) : Prologue.Saved origin pub := by
  obtain ⟨_, _, d⟩ := l.work.settled.projected
  have sp := l.work.settled.issue.regs.1.trans d.before.sp
  have rsp := (r.post.sp.symm.trans r.sp).trans sp
  apply saved.transport
  intro p lo hi
  refine (table a p (by omega)).trans ?_
  refine (ServicePilotRestoreRaw.off t _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans ?_
  refine (r.post.frame p (by unfold ServiceResidentReset.Written; omega)).trans ?_
  refine (l.fills.stack p (by omega)).trans ?_
  refine (l.exit.returned.above p (by change rep.target.cpu.r RSP ≤ p; rw [l.jump.call.call.sp]; omega)).trans ?_
  refine (word _ _ (by unfold reserved; omega)).trans ?_
  refine (l.jump.call.call.saved p (by omega) (by omega)).trans ?_
  exact (l.work.settled.issue.mirror p (by omega) (by omega)).trans
    (Admission.frame x l.work.settled.issue.parsed.row.owner p (.inl (by omega)))

#print axioms Link.spills
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
