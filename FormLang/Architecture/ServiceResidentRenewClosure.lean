import FormLang.Architecture.ServiceResidentRenewApprove
import FormLang.Architecture.ServiceResidentRenewMissing
import FormLang.Architecture.ServiceResidentRenewPrefix
import FormLang.Architecture.ServiceResidentRenewErase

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
variable {m lo hi : Nat}

/-- No interrupt fairness is assumed. Exactly the quiet low-byte polls
need wakes. Neither the high byte nor the final send needs one. -/
theorem Scheduled.completes (p : Scheduled r m s lo hi) (irq : Mask.Supply) (ie : Bool) :
    (∃ k b, drive origin ie st d irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Notify.Final b) ↔
      Mask.Enough irq s.reads (lo-s.reads-1) := by
  constructor
  · rintro ⟨k,b,ran,fin⟩
    apply Classical.byContradiction
    intro absent
    obtain ⟨i,q,park,_⟩ := p.missing absent
    exact no_exit p.prior p.reader (.inr ⟨i,q,park⟩) ie ran fin
  · intro en
    obtain ⟨q,cycle,_⟩ := p.close en
    exact ⟨_,_,cycle.execute ie⟩

/-- Observing *any* terminal state suffices; the schedule determines its
absolute streams, exact local time and the returned CPU before wiping. -/
theorem Scheduled.result {ie : Bool} (p : Scheduled r m s lo hi)
    (ran : drive origin ie st d irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b)
    (fin : Notify.Final b) :
    k = duration st m s.reads lo hi j ∧ ∃ q, b = Notify.post (.scrub q (Done.last q true)) ∧
      Cycle r st d irq k b ∧ q.reads = j ∧ q.rx = (Traffic.stream false ops).length ∧
      q.sent = Traffic.stream true ops ∧ q.ax = 1 ∧ q.pc = 0x1003da := by
  have en := (p.completes irq ie).mp ⟨k,b,ran,fin⟩
  obtain ⟨q,cycle,rest⟩ := p.close en
  obtain ⟨run,stop⟩ := cycle.execute ie
  have time := (exact_time run stop k).2.1.mp ⟨b,ran,fin⟩
  subst k
  cases Option.some.inj (ran.symm.trans run)
  exact ⟨rfl,q,rfl,cycle,rest⟩

#print axioms Scheduled.completes
#print axioms Scheduled.result

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
