import FormLang.Architecture.ServiceResidentRejoinCarry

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

open ServicePilotRecurring (counter)

theorem Link.timer (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    (small : counter x ≤ i) :
    counter (Echo.machine s) = counter x + (ServiceResidentCalls.work item).toList.length ∧
    counter (Echo.machine s) ≤ item.number := by
  have same : counter (resumed rep t) = counter rep.result := by
    rw [l.jump.restored, l.jump.complete.count]
    exact (clean r).2.2.2.1
  cases ex with
  | accepted tx rx =>
    have mem := tx.path.frame.2.2.1
    rw [Transmit.initial_machine] at mem
    have eq : counter (Echo.machine s) = counter rep.pub := by
      refine (rx.path.frame.2.2.1 0x117018 (by unfold Echo.Scratch; decide)).trans ?_
      refine (congrFun mem _).trans ?_
      refine ((a.stable a.path.run).2.2 _ (by decide) (by decide)).trans (same.trans ?_)
      exact ((l.work.publish.stable l.work.publish.path.run).2.2 0x117018 (by decide) (by decide)).symm
    rw [eq]
    exact Circulate.timer l.work small

theorem Link.words (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    (bounds : Issue.Words x) : Issue.Words (Echo.machine s) := by
  have held : Admission.Holds rep.after (Controller.complete rep.result item.frame.owner) := by
    apply l.work.settled.output.bank.transport
    intro u lo hi
    exact (Scheduler.advance_frame _).keep u (by unfold Scheduler.GP; omega)
      (by unfold Scheduler.Private; omega)
  intro j hj
  rw [(l.accepted r a ex).held j hj, ← held j hj]
  exact (l.work.settled.retained bounds).2 j hj

#print axioms Link.timer
#print axioms Link.words
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
