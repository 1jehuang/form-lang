import FormLang.Architecture.ServiceResidentTransmitSource
import FormLang.Architecture.ServiceResidentTransmitLimits

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)

/-- The issued hit and its chronological serial slot, at the first ACK PC.
The following receive is a device walk here, not an ACK instruction proof. -/
structure Sent (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat)
    (st : Status) (j : Nat) (ops : List Traffic.Op) (x : XSt) (e : Entry) (a : Slot)
    (v : XSt) (bank : Bank) (fs : List Frame) (t : S) : Prop where
  slot : a.Valid nonce st j ops e
  origin : Source ram f nonce x e v bank fs
  attempt : Outcome v st a.first a.out a.afterTX true (Traffic.send (e.bytes nonce)) t
  path : Trail st a.cost (initial v a.first a.out) t
  pc : t.pc = 0x11ea31
  reads : t.reads = a.afterTX
  wire : t.sent = a.out ++ e.bytes nonce

variable {ram f nonce st j ops x e a v bank fs t}

private theorem success {i k sent} (r : Outcome v st i sent k true ops t) :
    Trail st (8*(k-i)+209) (initial v i sent) t ∧ t.sent = sent ++ Answer.record v := by
  obtain ⟨_,_,full,_,_,price⟩ := r.result
  simp only [↓reduceIte] at price
  exact ⟨price.1 ▸ r.path,full.mpr rfl⟩

theorem Source.send (s : Source ram f nonce x e v bank fs) (slot : Slot.Valid a nonce st j ops e) :
    ∃ t, Sent ram f nonce st j ops x e a v bank fs t := by
  have tx : Traffic.Walk st a.first (Traffic.send (Answer.record v)) a.afterTX true
      (Traffic.send (e.bytes nonce)) := by rw [s.record]; exact slot.tx
  obtain ⟨t,res⟩ := execute s.code s.small s.live tx a.out
  have path := success res
  exact ⟨t,slot,s,res,path.1,res.pc,res.reads,path.2.trans (congrArg (a.out ++ ·) s.record)⟩

theorem Sent.output (s : Sent ram f nonce st j ops x e a v bank fs t) :
    t.sent = Traffic.stream true (a.ops nonce e) := by
  simp only [Slot.ops,Traffic.stream_append,Traffic.send_stream,Traffic.receive_stream,↓reduceIte,
    List.append_nil,s.wire,Slot.out]

theorem Sent.safe (s : Sent ram f nonce st j ops x e a v bank fs t) {k u}
    (p : run st k (initial v a.first a.out) = some u) :
    Controller.Sanitized ram e fs (machine u) ∧ Admission.Holds bank (machine u) ∧
    Answer.ticket (machine u) = e.ack nonce ∧ Ports (machine u) ∧
    (machine u).r 5 = e.frame.owner ∧ (machine u).m.mem = v.m.mem :=
  s.origin.preserves (((s.attempt.first k).2.2 u p).1)

#print axioms Source.send
#print axioms Sent.output
#print axioms Sent.safe

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
