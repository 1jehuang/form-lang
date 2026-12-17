import FormLang.Architecture.ServiceResidentNotifySwitch
import FormLang.Architecture.ServiceResidentNotifyChange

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

variable {s : Echo.S} {m : Nat} {new : Status} {i : Nat} {bytes : List Traffic.Op}

/-- Graft at the reached absolute cursor, not at a schedule estimate. The
same status tape witnesses the entire wire, selector and writer path. -/
theorem graft (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (h : Advance.Cycle r.visit u w m (.scan s (Advance.finish [] y))) {ok}
    (tx : Traffic.Walk new s.reads (Traffic.send (payload e.number)) i ok bytes) :
    ∃ alt b, (∀ q, q < s.reads → alt q = u q) ∧
      Advance.Cycle r.visit alt w m (.scan s (Advance.finish [] y)) ∧
      Outcome origin y e.number alt s.reads s.rx s.sent i ok bytes b ∧
      bill alt s.reads i ok bytes.length = bill new s.reads i ok bytes.length := by
  obtain ⟨alt,pre,tx',eq⟩ := switch u tx
  obtain ⟨b,out⟩ := (r.restart h).send s.rx s.sent tx'
  exact ⟨alt,b,pre,rebase r h (fun q _ => pre q),out,eq⟩

theorem graft_success (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (h : Advance.Cycle r.visit u w m (.scan s (Advance.finish [] y)))
    (tx : Traffic.Walk new s.reads (Traffic.send (payload e.number)) i true bytes) :
    ∃ alt b, (∀ q, q < s.reads → alt q = u q) ∧
      Cycle r alt w (m+bill new s.reads i true bytes.length) (.send b) ∧
      Mask.Start origin b ∧ b.reads = i ∧ b.rx = s.rx ∧ b.sent = s.sent ++ bytes.map Traffic.Op.byte := by
  obtain ⟨alt,b,pre,old,out,eq⟩ := graft r h tx
  rw [← eq]
  exact ⟨alt,b,pre,.drain rfl old (.sent out),out.success rfl,out.reads,out.rx,out.sent⟩

theorem graft_failure (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (h : Advance.Cycle r.visit u w m (.scan s (Advance.finish [] y)))
    (tx : Traffic.Walk new s.reads (Traffic.send (payload e.number)) i false bytes) :
    ∃ alt b, (∀ q, q < s.reads → alt q = u q) ∧
      Cycle r alt w (m+(bill new s.reads i false bytes.length+20532))
        (post (.scrub b (Done.last b false))) ∧
      b.reads = i ∧ b.rx = s.rx ∧ b.sent = s.sent ++ bytes.map Traffic.Op.byte := by
  obtain ⟨alt,b,pre,old,out,eq⟩ := graft r h tx
  obtain ⟨pc,cx⟩ := out.failure rfl
  obtain ⟨v,back⟩ := recover (out.base ▸ (r.restart old).armed) out.sp pc cx alt w
  rw [← eq]
  exact ⟨alt,v,pre,.drain rfl old (.refused out back),back.reads.trans out.reads,
    back.rx.trans out.rx,back.sent.trans out.sent⟩

#print axioms graft
#print axioms graft_success
#print axioms graft_failure

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
