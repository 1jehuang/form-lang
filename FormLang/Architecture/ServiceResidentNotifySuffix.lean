import FormLang.Architecture.ServiceResidentNotifyView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

theorem extend {ie m} {ack : Echo.S} {left ph view}
    (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (old : Advance.Cut r.visit ie u w m 0 (.scan ack (Advance.finish [] y))
      ⟨ack.reads,ack.rx,ack.sent,y⟩)
    (sent : ack.sent = a.out ++ e.bytes nonce)
    (next : Slice origin y e.number ie u ack.reads ack.rx ack.sent k left ph view) :
    Cut r ie u w (m+k) left ph view := by
  have prior : a.first ≤ ack.reads ∧ ack.reads ≤ a.first+52000000 := old.status
  have later := next.status
  refine ⟨next.seen, by omega, ?_, ?_, ?_, ?_, ?_, next.wipe, ?_⟩
  · rw [next.rx]; exact old.rx
  · obtain ⟨i,hi,h⟩ := next.sent
    have len : (e.bytes nonce).length = 35 := by
      rw [← r.visit.receipt.sent.origin.record, Transmit.length]
    refine ⟨35+i, by omega, ?_⟩
    rw [h, sent, List.append_assoc, List.take_append, List.take_of_length_le (show (e.bytes nonce).length ≤ 35+i by omega),
      len, Nat.add_sub_cancel_left]
  · have h : Controller.Sanitized ram e fs y := old.clean
    refine ⟨?_, h.fresh.transport (fun p _ => congrFun next.memory p),
      h.pending.transport (fun p _ _ => congrFun next.memory p), ?_⟩
    · intro p lo hi
      rw [← h.stage p lo hi, Scrub.Low.byte, Scrub.Low.byte, next.memory]
    · intro p hp
      rw [← h.slot p hp, Scrub.Low.byte, Scrub.Low.byte, next.memory]
  · exact old.held.transport fun p _ _ => congrFun next.memory p
  · intro p hp hq hg
    rw [next.memory]
    exact old.exterior p hp hq hg
  · intro u' w' irq hu hw
    have first := drive_prior (old.replay u' w' irq
      (fun q lo hi => hu q lo (Nat.lt_of_lt_of_le hi later.1))
      (fun q lo hi => hw q lo (by rw [next.rx]; exact hi)))
    exact append first (next.replay u' w' irq (fun q lo hi => hu q (Nat.le_trans prior.1 lo) hi))

#print axioms extend
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
