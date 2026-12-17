import FormLang.Architecture.ServiceResidentRejoinCursors
import FormLang.Architecture.ServiceResidentRejoinTransmit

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

theorem Link.walk (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps s} (ex : Refusal.Exchange origin pub st d j rx sent steps (.ack s)) :
    ServiceResident.Raw.Follows d rx (Traffic.receive (item.ack nonce)) ∧
    Traffic.Walk st j (Traffic.send (item.bytes nonce) ++ Traffic.receive (item.ack nonce))
      s.reads true (Traffic.send (item.bytes nonce) ++ Traffic.receive (item.ack nonce)) ∧
    s.rx = rx + 17 := by
  cases ex with
  | accepted tx rx =>
    obtain ⟨clean, bank⟩ := l.ready r a
    obtain ⟨_, _, ticket, _⟩ := tx.path.clean clean bank (l.ports r a).1
    obtain ⟨_, src, back⟩ := rx.plan.accepted
    rw [Echo.ticket, ticket, (l.wire r a).2.1] at src back
    rw [tx.reads] at back
    obtain ⟨ops, full, _⟩ := Transmit.sent tx.walk
    rw [full.mp rfl, List.take_length] at ops
    have front := tx.walk
    rw [ops, (l.wire r a).1] at front
    refine ⟨src, ?_, rx.rx.trans rx.plan.time.1⟩
    rw [rx.reads]
    exact front.append back

#print axioms Link.walk

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
