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

theorem Link.cursors (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s)) :
    (∀ p, p < 0x101000 → (Echo.machine s).m.mem p = pub.m.mem p) ∧
    (Echo.machine s).m.mem 0x109000 = pub.m.mem 0x109000 ∧
    s.sent = sent ++ item.bytes nonce ∧ s.rx = rx+17 ∧ s.bp = item.frame.owner ∧
    j+52 ≤ s.reads ∧ s.reads ≤ j+52000000 := by
  cases ex with
  | accepted tx rx =>
    obtain ⟨c, bank⟩ := l.ready r a
    obtain ⟨_, _, _, _, owner⟩ := tx.path.clean c bank (l.ports r a).1
    have mem (p) (hp : ¬ Echo.Scratch p) : (Echo.machine s).m.mem p = pub.m.mem p :=
      (rx.path.frame.2.2.1 p hp).trans (congrFun tx.path.frame.2.2.1 p)
    refine ⟨fun p hp => mem p (by unfold Echo.Scratch; omega),
      mem _ (by unfold Echo.Scratch; decide), rx.path.frame.1.trans ?_,
      rx.rx.trans rx.plan.time.1, rx.owner.trans (owner.trans a.owner), ?_⟩
    · rw [← (l.wire r a).1]
      exact tx.result.2.2.1.mpr rfl
    · obtain ⟨_, full, _, tl, th, _⟩ := tx.result
      have len := full.mp rfl
      simp only [↓reduceIte] at tl th
      have te := tx.reads
      have re := rx.reads
      have bounds := rx.plan.time
      omega

theorem Link.enabled (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s)) :
    (Echo.machine s).r 15 = x.r 15 ∧ Transmit.Ports (Echo.machine s) ∧
    Controller.CleanStage (Echo.machine s) := by
  cases ex with
  | accepted tx rx =>
    obtain ⟨c, bank⟩ := l.ready r a
    obtain ⟨safe, accounts, _, ports, _⟩ := tx.path.clean c bank (l.ports r a).1
    refine ⟨?_, ⟨?_, rx.port.trans ports.2⟩, (rx.path.clean safe accounts).1.stage⟩
    · change s.base.r 15 = _
      rw [rx.path.frame.2.1]
      have frame := tx.path.frame.2.2.2
      have regs := a.path.regs
      rw [Transmit.initial_machine] at frame
      rw [Answer.entry_cpu] at regs
      have saved := ((l.saved r).2 15 (by decide)).trans
        ((Permit.service l.work.settled.service).trans (Permit.issue l.work.settled.issue))
      refine (frame 15 ?_ ?_ ?_ ?_ ?_ ?_).trans ((regs 15 ?_ ?_ ?_ ?_).trans saved) <;> decide
    · change s.base.r 3 = _
      rw [rx.path.frame.2.1]
      exact ports.1

#print axioms Link.cursors
#print axioms Link.enabled

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
