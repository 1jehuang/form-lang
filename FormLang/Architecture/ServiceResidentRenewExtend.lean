import FormLang.Architecture.ServiceResidentRenewView
import FormLang.Architecture.ServiceResidentRenewKeep
import FormLang.Architecture.ServiceResidentRenewEdges

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {ie : Bool} {i left : Nat} {ph : Notify.Phase} {view : Refusal.View} {q : S}

theorem extend {m} (prior : Notify.Cycle r u w m (.send s))
    (a0 : Reader ram origin nonce e a bank s)
    (next : Slice origin e.number ie u w irq s i left ph q) :
    Cut r ie u w irq (m+i) left ph ⟨q.reads,q.rx,q.sent,machine q⟩ := by
  obtain ⟨obs,old⟩ := (prior.cut (prior.execute ie irq).1).2.2.1
  have eq : (⟨s.reads,s.rx,s.sent,machine s⟩ : Refusal.View) = obs := Option.some.inj old.seen
  subst obs
  obtain ⟨clean,held,ext⟩ := keep (s := s) (t := q) old.clean old.held old.exterior next.memory
  have polls := a0.polls.1
  have rx := a0.rx
  have later := next.status
  have bounds := next.rx
  refine ⟨next.seen, Nat.le_trans old.status.1 later, ?_, ?_, clean, held, ext, next.wipe, ?_⟩
  · change Echo.cursor a ≤ q.rx ∧ q.rx ≤ Echo.cursor a + 19
    omega
  · obtain ⟨j,hj,out⟩ := next.sent
    have len : (e.bytes nonce ++ Notify.payload e.number).length = 47 := by
      rw [List.length_append, Notify.length, ← r.visit.receipt.sent.origin.record, Transmit.length]
    refine ⟨47+j, by omega, ?_⟩
    change q.sent = _
    rw [out, a0.sent, List.take_append, List.take_of_length_le
      (show (e.bytes nonce ++ Notify.payload e.number).length ≤ 47+j by omega),
      len, Nat.add_sub_cancel_left, List.append_assoc, List.append_assoc, List.append_assoc]
  · intro u' w' g hu hw hg
    have pre := drive_prior (old.replay u' w' g
      (fun p lo hi => hu p lo (Nat.lt_of_lt_of_le hi later))
      (fun p lo hi => hw p lo (Nat.lt_of_lt_of_le hi bounds.1)))
    rw [hand a0.ready.start.pc ie] at pre
    exact append pre (next.replay u' w' g (fun p lo hi => hu p (by omega) hi)
      (fun p lo hi => hw p (by omega) hi) (fun p lo hi => hg p (by omega) hi))

#print axioms extend
end FormLang.Architecture.ServiceResidentWitnessElf.Renew
