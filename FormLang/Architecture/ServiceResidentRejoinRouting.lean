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

open Echo (cleared update complement sh target destination) in
/-- Fixed 64-bit resident projection after the mixed publication and its ACK. -/
theorem Link.endpoint (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s))
    (fit : x.r 13 < 2^16) :
    s.mask = Advance.remaining x item ∧
    s.pc = (if Advance.remaining x item = 0 then 0x11eb05 else 0x11e541) ∧
    s.sp = 0x11af90 ∧ s.bp = item.frame.owner ∧ s.r12 = 0x3f8 := by
  have small : item.frame.owner < 16 := a.initial.small
  have sp : s.sp = 0x11af90 := (l.accepted r a ex).sp
  have regs := a.path.regs
  rw [Answer.entry_cpu] at regs
  cases ex with
  | @accepted _ _ out _ _ _ _ tx rx =>
    have frame := tx.path.frame.2.2.2
    rw [Transmit.initial_machine] at frame
    have mask : (Transmit.machine out).r 13 = x.r 13 := by
      have saved := ((l.saved r).2 13 (by decide)).trans l.work.settled.caller.2.1
      refine (frame 13 ?_ ?_ ?_ ?_ ?_ ?_).trans ((regs 13 ?_ ?_ ?_ ?_).trans saved) <;> decide
    obtain ⟨c, bank⟩ := l.ready r a
    obtain ⟨_, _, _, ports, bp⟩ := tx.path.clean c bank (l.ports r a).1
    have owner := bp.trans a.owner
    have clear : (cleared (Echo.source (Transmit.machine out) out.sent)).mask =
        Scheduler.unmark (x.r 13) item.frame.owner := by
      change update ((Transmit.machine out).r 13) (complement (sh ((Transmit.machine out).r 5))) = _
      rw [mask, owner, Echo.change fit small]
    refine ⟨?_, ?_, sp,
      rx.owner.trans owner, rx.port.trans ports.2⟩
    · rw [rx.mask, ite_eq_left rfl, clear]
      rfl
    rw [rx.pc, target, ite_eq_left rfl, clear, destination,
      Nat.mod_eq_of_lt (Scheduler.unmark_bound fit item.frame.owner)]
    rfl

#print axioms Link.endpoint
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
