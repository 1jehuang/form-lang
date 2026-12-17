import FormLang.Architecture.ServiceResidentRenewView
import FormLang.Architecture.ServiceResidentRenewEdges
import FormLang.Architecture.ServiceResidentRenewState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
variable {origin : XSt} {count n i : Nat} {u w : Status} {irq : Mask.Supply} {s t q : S}

theorem Decision.consumed (p : Decision origin count u w irq s n t) : t.rx ≤ s.rx+2 := by
  cases p with
  | refused reason _ _ => cases reason.1 <;> omega
  | search a _ _ => exact Nat.le_of_eq a.branch.count
  | stop _ _ r _ => exact Nat.le_of_eq r.rx

/-- Lift a prefix up to (but not including) RET's entry into scrub.
The search boundary remains an active processor. -/
theorem live (p : Done.Flow u w irq i s q) (pc : q.pc ≠ 0x1003da)
    (rx : q.rx ≤ s.rx+2) (out : ∃ m, m ≤ 12 ∧ q.sent = s.sent ++ (Sys.KResident.done count).take m)
    (ie : Bool) (left : Nat) : Slice origin count ie u w irq s i left (Notify.post (.active q)) q := by
  obtain ⟨mem,reads,low,_,replay⟩ := p.effect
  refine ⟨rfl,reads,⟨low,rx⟩,out,mem,trivial,?_⟩
  intro u' w' g A B C
  have active : Done.hand ie q = .active q := ite_eq_right pc
  rw [← active]
  exact drive_post (Done.active_run (replay u' w' g A B C).run)

theorem idle (p : Mask.Path u w irq i s q) (rx : q.rx = s.rx) (quiet : ¬Mask.exit q.pc)
    (ie : Bool) (left : Nat) : Slice origin count ie u w irq s i left (Notify.post (.active q)) q := by
  exact live (.cpu p) (fun eq => quiet (.inl eq)) (by omega)
    ⟨0,by decide,by simp [p.effect.2.2.1]⟩ ie left

private theorem atBytes (p : Decision origin count u w irq s n t)
    (f : Done.Flow u w irq i s q) (r : Done.Flow u w irq (n-i) q t) :
    ∃ m, m ≤ 12 ∧ q.sent = s.sent ++ (Sys.KResident.done count).take m := by
  obtain ⟨m,size,all⟩ := p.output
  obtain ⟨xs,a⟩ := f.effect.2.2.2.1
  obtain ⟨ys,b⟩ := r.effect.2.2.2.1
  rw [all,a,List.append_assoc] at b
  have eq := List.append_cancel_left b
  have le : xs.length ≤ m := by
    have := congrArg List.length eq
    simp only [List.length_take,List.length_append] at this
    omega
  have take := congrArg (List.take xs.length) eq
  rw [List.take_take,Nat.min_eq_left le,List.take_left] at take
  exact ⟨xs.length,Nat.le_trans le size,a.trans (congrArg (s.sent ++ ·) take.symm)⟩

theorem Decision.live_at (p : Decision origin count u w irq s n t) (ie : Bool)
    (le : i ≤ n) (early : i = n → t.pc ≠ 0x1003da) (left : Nat) :
    ∃ ph q, Slice origin count ie u w irq s i left ph q := by
  obtain ⟨q,run,path,after⟩ := p.clock.cuts i le
  have pc : q.pc ≠ 0x1003da := by
    intro ret
    have atEnd := (p.clock.first i).mp ⟨q,run,.inl ret⟩
    subst i
    cases Option.some.inj (run.symm.trans p.clock.path.run)
    exact early rfl ret
  exact ⟨_,q,live path pc (Nat.le_trans after.effect.2.2.1 p.consumed) (atBytes p path after) ie left⟩

#print axioms Decision.consumed
#print axioms live
#print axioms idle
#print axioms Decision.live_at

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
