import FormLang.Architecture.ServiceResidentPermitLedger

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
/-- Absolute receive position after the reply and 17-byte ACK. This
covers arbitrary replacement tapes, not just the approved continuation. -/
def requested (a : Transmit.Slot) (d : Status) :=
  Mask.word (d (Echo.cursor a+17)) (d (Echo.cursor a+18))

/-- Available, successful samples. Unlike the high byte, the low byte may
need arbitrarily many wakes. This predicate does not decide authorization. -/
structure Sample (u w : Status) (irq : Mask.Supply) (s : S) (lo hi : Nat) : Prop where
  low : Traffic.Poll u s.reads (.idle (w s.rx)) lo true
  high : Traffic.Poll u lo (.rx (w (s.rx+1))) hi true
  interrupts : Mask.Enough irq s.reads (lo-s.reads-1)

open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

/-- Evidence for the exact next packet CPU, tied to this occurrence.
Authorization is relative to a session value, not just the register read
by the mask instruction. No reinitialization, new header or fresh bank. -/
structure Accepted (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (enabled : Nat) (u w : Status) (irq : Mask.Supply) (k : Nat) (q : S) : Prop where
  enabledAt : Has enabled x e
  cycle : Renew.Cycle r u w irq k (Notify.post (.active q))
  arrival : ∃ m s lo, Notify.Cycle r u w m (.send s) ∧ Renew.Reader ram origin nonce e a bank s ∧
    s.r15 = enabled ∧ Mask.pair w s = requested a w ∧ Done.Choice u w irq s lo q ∧
    k = m + Mask.acceptedCost (lo-s.reads) (q.reads-lo)
  nonempty : requested a w ≠ 0
  subset : requested a w &&& enabled = requested a w

#print axioms requested
#print axioms Sample
#print axioms Accepted

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
