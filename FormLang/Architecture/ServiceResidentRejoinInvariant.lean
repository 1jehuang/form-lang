import FormLang.Architecture.ServiceResidentRejoinFront
import FormLang.Architecture.ServiceResidentRejoinIdle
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

/-- Current wrapper text, the idle peer and the scrubbed arena come from
three different preserved regions. The exterior need not be unchanged. -/
theorem Link.fresh (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Preemption.Fresh ram (resumed rep t) := by
  refine ⟨?_,l.idle r,(clean r).2.1.arena⟩
  intro p lo hi
  exact (l.same r p (by omega) (by omega) (by omega)).trans
    (l.work.settled.fresh.text p lo hi)

/-- Do not use the reference settlement as a settlement on the new RAM. -/
theorem Link.kept (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {s : Gate.S} (cut : Answer.run k (Answer.entry item.response (resumed rep t)) = some s) :
    Controller.CleanStage s.cpu ∧ Preemption.Fresh ram s.cpu ∧
      Admission.Holds rep.after s.cpu ∧ s.cpu.m.mem 0x11b408 = nonce := by
  have d := l.billed r
  have keep := (a.stable cut).2.2
  refine ⟨?_,a.fresh cut (l.fresh r),a.accounts cut d.bank,
    (keep _ (by decide) (.inl (by decide))).trans d.boot⟩
  intro p lo hi
  rw [Scrub.Low.byte, keep _ (by unfold cell; omega) (.inl (by unfold cell; omega))]
  exact (clean r).2.2.1 p lo hi

#print axioms Link.fresh
#print axioms Link.kept

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
