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
open ServicePilotWirePoll (Status)

/-- Derive the ACK guard and expected ticket from the actual TX result,
including its absolute cursors. No settled-path witness for pub is required. -/
theorem Link.reply (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st j sent endAt ok ops s} (arm : Refusal.Armed origin pub)
    (tx : Transmit.Outcome pub st j sent endAt ok ops s) :
    Echo.Ready (Echo.source (Transmit.machine s) s.sent) ∧
      Answer.ticket (Transmit.machine s) = item.ack nonce := by
  obtain ⟨clean,bank⟩ := l.ready r a
  obtain ⟨_,_,ticket,ports,owner⟩ := tx.path.clean clean bank (l.ports r a).1
  have state := arm.tx tx.path
  have small : (Transmit.machine s).r 5 < 16 := by
    rw [owner,a.owner]; exact a.initial.small
  exact ⟨⟨Echo.attached state.code,state.sp,small,ports.2⟩,ticket.trans (l.wire r a).2.1⟩

/-- All status and data tapes from the live publication. Neither permission
to report success nor a receipt for the original CPU is an input. -/
theorem Link.exchange (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin} (arm : Refusal.Armed origin pub) (st data : Status) (io : Repeat.Channels) :
    ∃ steps last, Refusal.Exchange origin pub st data io.reads io.rx io.sent steps last := by
  have small : pub.r 5 < 16 := by rw [a.owner]; exact a.initial.small
  obtain ⟨j,ok,ops,b,tx⟩ := Transmit.total a.code small (l.ports r a).1 st io.reads io.sent
  cases ok with
  | false =>
    obtain ⟨_,fault⟩ := (arm.tx tx.path).recover st data b.reads io.rx b.sent
    exact ⟨_,_,.short tx fault⟩
  | true =>
    obtain ⟨_,_,pass,k,z,rx,_⟩ := Echo.classify _ st data b.reads io.rx _ (l.reply r a arm tx).1
    cases pass with
    | false =>
      obtain ⟨_,fault⟩ := ((arm.tx tx.path).rx rx).recover st data z.reads z.rx z.sent
      exact ⟨_,_,.refused tx rx fault⟩
    | true => exact ⟨_,_,.accepted tx rx⟩

#print axioms Link.reply
#print axioms Link.exchange

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
