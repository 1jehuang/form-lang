import FormLang.Architecture.ServiceResidentRejoinArmed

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

/-- In the fixed 64-bit projection, only the consumed ACK prefix must match. -/
theorem Link.match_iff (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    {origin st d j rx sent steps last} (ex : Refusal.Exchange origin pub st d j rx sent steps last)
    (saved : Refusal.Anchor origin x) :
    (∃ z, last = .ack z) ↔ ServiceResident.Raw.Follows d rx (Traffic.receive (item.ack nonce)) ∧
      ∃ m n, Traffic.Walk st j (Traffic.send (item.bytes nonce)) m true (Traffic.send (item.bytes nonce)) ∧
        Traffic.Walk st m (Traffic.receive (item.ack nonce)) n true (Traffic.receive (item.ack nonce)) := by
  rw [← (l.wire r a).1]
  cases ex with
  | short tx _ =>
    constructor
    · rintro ⟨_, h⟩; contradiction
    · rintro ⟨_, _, _, walk, _⟩
      exact Bool.noConfusion (tx.walk.unique walk).2.1
  | refused tx rx _ =>
    constructor
    · rintro ⟨_, h⟩; contradiction
    · rintro ⟨src, j, endAt, walk, ackWalk⟩
      obtain ⟨ready, ticket⟩ := l.reply r a (l.armed r a saved) tx
      have h := rx.accepts ready
      rw [Echo.ticket, ticket, tx.reads, (tx.walk.unique walk).1] at h
      exact Bool.noConfusion (h.mpr ⟨src, endAt, ackWalk⟩)
  | accepted tx rx =>
    constructor
    · intro _
      obtain ⟨ready, ticket⟩ := l.reply r a (l.armed r a saved) tx
      have h := rx.accepts ready
      rw [Echo.ticket, ticket, tx.reads] at h
      obtain ⟨src, l, ackWalk⟩ := h.mp rfl
      obtain ⟨ops, full, _⟩ := Transmit.sent tx.walk
      rw [full.mp rfl, List.take_length] at ops
      exact ⟨src, _, l, ops ▸ tx.walk, ackWalk⟩
    · exact fun _ => ⟨_, rfl⟩

#print axioms Link.match_iff

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
