import FormLang.Architecture.ServiceResidentRepeatHandoff

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

private theorem latch_shape (p : Refill.Phase) : latch p = .prior p ∨
    ∃ v : S, p = .read (.active v) ∧ v.pc = 0x11ec40 := by
  cases p with
  | prior _ => exact .inl rfl
  | read a =>
    cases a with
    | active v =>
      by_cases pc : v.pc = 0x11ec40
      · exact .inr ⟨v,rfl,pc⟩
      · exact .inl (ite_eq_right pc)
    | _ => exact .inl rfl

theorem split {origin ie u w irq m p q} (run : drive origin ie u w irq m (latch p) = some q) :
    (∃ t, q = .prior t ∧ latch t = .prior t ∧ Refill.drive origin ie u w irq m p = some t) ∨
    ∃ k v j, m = k+j ∧ Refill.drive origin ie u w irq k p = some (.read (.active v)) ∧
      v.pc = 0x11ec40 ∧ drive origin ie u w irq j (enter v) = some q := by
  induction m generalizing p with
  | zero =>
    rw [drive] at run
    cases run
    rcases latch_shape p with same | ⟨v,rfl,pc⟩
    · exact .inl ⟨p,same,same,rfl⟩
    · exact .inr ⟨0,v,0,rfl,rfl,pc,by rw [latch,ite_eq_left pc]; rfl⟩
  | succ m ih =>
    rcases latch_shape p with same | ⟨v,rfl,pc⟩
    · rw [same,drive,tick] at run
      cases step : Refill.tick origin ie u w irq p with
      | none => rw [step] at run; contradiction
      | some s =>
        rw [step] at run
        rcases ih (p := s) run with ⟨t,h,ht,path⟩ | ⟨k,v,j,len,path,pc,tail⟩
        · exact .inl ⟨t,h,ht,by rw [Refill.drive,step]; exact path⟩
        · exact .inr ⟨k+1,v,j,by omega,by rw [Refill.drive,step]; exact path,pc,tail⟩
    · rw [latch,ite_eq_left pc] at run
      exact .inr ⟨0,v,m+1,(Nat.zero_add _).symm,rfl,pc,run⟩

#print axioms split

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
