import FormLang.Architecture.ServiceResidentRejoinFront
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

theorem Link.pending (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Intake.Pending (resumed rep t) (item.frame :: rep.pending) := by
  obtain ⟨_, _, d⟩ := l.work.settled.projected
  exact d.before.pending.transport fun a lo hi =>
    (l.same r a (by omega) (by omega) (.inr lo)).trans (l.work.settled.post.slots a lo)

theorem Link.popped (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : Intake.Pending (Controller.publish (resumed rep t) item.frame.owner) rep.pending ∧
      ∀ d, d < 271 → Scrub.Low.byte (Controller.publish (resumed rep t) item.frame.owner)
        (Admission.start item.frame.owner + d) = 0 := by
  have p := l.pending r
  have done := ServiceResidentPacked.cleared (resumed rep t) item.frame.owner (p.rows _ (.head _)).owner
  unfold Controller.publish
  refine ⟨p.pop.transport (fun a lo _ => Publish.frame _ a (by omega)), ?_⟩
  intro d hd
  rw [Scrub.Low.byte, Publish.frame _ _ (by unfold cell Admission.start; omega)]
  exact done.zero d hd

#print axioms Link.pending
#print axioms Link.popped
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
