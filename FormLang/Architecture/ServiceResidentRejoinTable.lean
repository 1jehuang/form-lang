import FormLang.Architecture.ServiceResidentRejoinRouting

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

/-- The fixed 64-bit ACK projection retains the scheduler table at the same pointer. -/
theorem Link.active (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    {ptr} (small : x.r 13 < 2^16) (tbl : Scheduler.Table x ptr (Advance.remaining x item)) :
    Scheduler.Active (Echo.machine s) ptr (Advance.remaining x item) := by
  refine ⟨tbl.transport ?_, (l.endpoint r a ex small).1⟩
  intro p hp
  unfold Scheduler.GP at hp
  cases ex with
  | accepted tx rx =>
    have mem := tx.path.frame.2.2.1
    rw [Transmit.initial_machine] at mem
    refine (rx.path.frame.2.2.1 p (by unfold Echo.Scratch; omega)).trans ((congrFun mem p).trans ?_)
    refine ((a.stable a.path.run).2.2 p (by omega) (by omega)).trans ?_
    exact (l.same r p (by omega) (by omega) (.inr (by omega))).trans
      (l.work.settled.post.slots p (by omega))

#print axioms Link.active
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
