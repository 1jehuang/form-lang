import FormLang.Architecture.ServiceResidentRejoinPorts
import FormLang.Architecture.ServiceResidentRejoinIsolated
import FormLang.Architecture.ServiceResidentRejoinPost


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

/-- Fixed 64-bit resident projection after the mixed publication and its ACK. -/
theorem Link.accepted (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s)) :
    Controller.Live ram nonce item.number rep.after rep.pending (Echo.machine s) := by
  cases ex with
  | accepted tx rx =>
    obtain ⟨c, bank⟩ := l.ready r a
    obtain ⟨safe, accounts, _⟩ := tx.path.clean c bank (l.ports r a).1
    obtain ⟨_, _, number, session⟩ := l.wire r a
    obtain ⟨san, held, _⟩ := rx.path.clean safe accounts
    obtain ⟨_, _, delivery⟩ := l.work.settled.projected
    obtain ⟨_, _, mem, frame⟩ := tx.path.frame
    rw [Transmit.initial_machine] at mem frame
    have regs := a.path.regs
    rw [Answer.entry_cpu] at regs
    have caller := (l.saved r).1.trans <| l.work.settled.caller.1.trans delivery.before.sp
    have sp : (Echo.machine s).r RSP = 0x11af90 := by
      refine rx.stack.trans ((frame RSP ?_ ?_ ?_ ?_ ?_ ?_).trans
        ((regs RSP ?_ ?_ ?_ ?_).trans caller)) <;> decide
    have keep (q : Nat) (hq : ¬ Echo.Scratch q) :
        (Echo.machine s).m.mem q = pub.m.mem q :=
      (rx.path.frame.2.2.1 q hq).trans (congrFun mem q)
    refine ⟨sp, ?_, held, san.pending,
      (keep _ (by unfold Echo.Scratch; decide)).trans number,
      (keep _ (by unfold Echo.Scratch; decide)).trans session, san.fresh⟩
    apply (clean r).1.transport (sp.trans caller.symm)
    intro p hp
    exact (keep p (by unfold Echo.Scratch; omega)).trans 
      ((a.stable a.path.run).2.2 p (by omega) (by omega))

#print axioms Link.accepted

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
