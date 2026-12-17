import FormLang.Architecture.ServiceResidentPermitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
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
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

theorem Sample.allow {i : Nat} (p : Sample u w irq s lo hi) (rd : Renew.Ready origin i s)
    (same : s.r15 = enabled) (ok : Mask.pair w s &&& enabled = Mask.pair w s) :
    ∃ q, Done.Choice u w irq s lo q ∧ q.reads = hi := by
  have seen : Mask.Seen u w s lo hi := ⟨p.low, p.high, by rw [same, ok]⟩
  obtain ⟨low, high, cap, q, clock, branch, reads⟩ := rd.start.accept seen p.interrupts
  subst hi
  exact ⟨q, ⟨seen, p.interrupts, Nat.lt_of_sub_pos low,
    Nat.lt_of_sub_pos high, cap, clock, branch⟩, rfl⟩

theorem Sample.offset (h : Renew.Reader ram origin nonce e a bank s) (w : Status) :
    Mask.pair w s = requested a w := by
  rw [Mask.pair, h.rx]
  rfl

#print axioms Sample.allow
#print axioms Sample.offset

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
