import FormLang.Architecture.ServiceResidentRefillClock
import FormLang.Architecture.ServiceResidentRenewExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {x : XSt} {ie : Bool} {u w : Status} {irq : Mask.Supply}
variable {k n : Nat} {p t : Notify.Phase} {ph : Phase} {s : S}

theorem latch_cases (p : Notify.Phase) : latch p = .prior p ∨
    ∃ s, p = Notify.post (.active s) ∧ s.pc = 0x11e4c0 := by
  unfold latch
  split
  · rename_i s
    split
    · next pc => exact .inr ⟨s,rfl,pc⟩
    · exact .inl rfl
  · exact .inl rfl

/-- No earlier boundary can be crossed while the old evaluator is still
stepping. In particular no quiet wait is turned into a wake here. -/
theorem prior (run : Renew.drive x ie u w irq k p = some t) :
    drive x ie u w irq k (latch p) = some (latch t) := by
  induction k generalizing p with
  | zero => rw [Renew.drive] at run; cases run; rfl
  | succ k ih =>
    rcases latch_cases p with same | ⟨s,rfl,pc⟩
    · rw [same, drive, tick]
      rw [Renew.drive] at run
      cases step : Renew.tick x ie u w irq p with
      | none => rw [step] at run; contradiction
      | some q => rw [step] at run; exact ih (p := q) run
    · have stop : Notify.Final (Notify.post (.active s)) := pc
      have short := (Renew.exact_time (origin := x) (ie := ie) (st := u) (d := w) (irq := irq)
        (n := 0) (s := Notify.post (.active s)) rfl stop (k+1)).1
      exact (Nat.not_succ_le_zero k (short.mp (by rw [run]; exact nofun))).elim

/-- Every defined cut is either an original prefix or has one genuine
nonempty permission branch followed by exactly the remaining Relay ticks. -/
theorem split (run : drive x ie u w irq n (latch p) = some ph) :
    (∃ q, ph = .prior q ∧ latch q = .prior q ∧ Renew.drive x ie u w irq n p = some q) ∨
    ∃ k s j t, n = k+j ∧ ph = .read t ∧
      Renew.drive x ie u w irq k p = some (Notify.post (.active s)) ∧ s.pc = 0x11e4c0 ∧
      Relay.cpu x ie u w irq j (.active s) = some t := by
  induction n generalizing p with
  | zero =>
    rw [drive] at run
    cases run
    rcases latch_cases p with same | ⟨s,rfl,pc⟩
    · exact .inl ⟨p,same,same,rfl⟩
    · exact .inr ⟨0,s,0,.active s,rfl,hand pc,rfl,pc,rfl⟩
  | succ n ih =>
    rcases latch_cases p with same | ⟨s,rfl,pc⟩
    · rw [same,drive,tick] at run
      cases step : Renew.tick x ie u w irq p with
      | none => rw [step] at run; contradiction
      | some q =>
        rw [step] at run
        rcases ih (p := q) run with ⟨t,h,ht,path⟩ | ⟨k,s,j,t,len,h,path,pc,cpu⟩
        · exact .inl ⟨t,h,ht,by rw [Renew.drive,step]; exact path⟩
        · exact .inr ⟨k+1,s,j,t,by omega,h,by rw [Renew.drive,step]; exact path,pc,cpu⟩
    · rw [hand pc,read_eq] at run
      cases e : Relay.cpu x ie u w irq (n+1) (.active s) with
      | none => rw [e] at run; contradiction
      | some t =>
        rw [e] at run
        exact .inr ⟨0,s,n+1,t,by omega,(Option.some.inj run).symm,rfl,pc,e⟩

#print axioms latch_cases
#print axioms prior
#print axioms split

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
