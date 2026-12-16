import FormLang.Architecture.ServiceResidentIssueExecution

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

private theorem backing_bank (x e) (p : Nat) (h : 0x11b800 ≤ p) :
    backing x e p = x.m.mem p := by
  unfold backing
  split
  · rfl
  · simp [spill, X86.upd, show p ≠ 0x11afa0 by omega, show p ≠ 0x11af98 by omega]

/-- In the fixed resident projection the epoch is already visible one step
before the fuel store. Both states preserve every other account. -/
theorem Execution.store {x e y w z q} (a : Execution x e y w)
    (g : Gate.Accepted z x e.frame.owner) (eq : choice x e = .run q) :
    ∃ v, drive (elapsed x e - 1) (Gate.entry z) = some ⟨0x11e6c4,v⟩ ∧
      step ⟨0x11e6c4,v⟩ = some ⟨0x11e6cb,w⟩ ∧
      account bankLayout v e.frame.owner = ⟨(current x e).epoch+1,(current x e).fuel⟩ ∧
      account bankLayout w e.frame.owner = ⟨(current x e).epoch+1,(current x e).fuel-q.code.length⟩ ∧
      ∀ i, i ≠ e.frame.owner → account bankLayout v i = account bankLayout x i ∧
        account bankLayout w i = account bankLayout x i := by
  obtain ⟨_,_,v,pre,mv,last⟩ := a.paid q eq
  obtain ⟨_,u,st,fin⟩ := last
  have mw := a.mem
  rw [eq,writes,← mv] at mw
  refine ⟨v,?_,st.trans (congrArg some (show u = _ from fin)),?_,?_,?_⟩
  · have pos : 1 ≤ ticks x e := by
      unfold ticks
      cases e.frame.decode <;> simp [charge] <;> omega
    rw [elapsed,Nat.add_sub_assoc pos,drive_add,chain a.parsed g]
    exact pre.drive
  · simp only [account,bankLayout,show 2^4 = 16 by rfl,mv,X86.upd,ite_true,
      ite_eq_right (show 0x11b808+16*e.frame.owner ≠ 0x11b800+16*e.frame.owner by omega)]
    rw [backing_bank _ _ _ (by omega)]
    rfl
  · simp only [account,bankLayout,show 2^4 = 16 by rfl,mw,mv,X86.upd,ite_true,
      ite_eq_right (show 0x11b800+16*e.frame.owner ≠ 0x11b808+16*e.frame.owner by omega)]
  · intro i hi
    simp only [account,bankLayout,show 2^4 = 16 by rfl,mw,mv,X86.upd,
      ite_eq_right (show 0x11b800+16*i ≠ 0x11b800+16*e.frame.owner by omega),
      ite_eq_right (show 0x11b808+16*i ≠ 0x11b800+16*e.frame.owner by omega),
      ite_eq_right (show 0x11b800+16*i ≠ 0x11b808+16*e.frame.owner by omega),
      ite_eq_right (show 0x11b808+16*i ≠ 0x11b808+16*e.frame.owner by omega),
      backing_bank x e (0x11b800+16*i) (by omega),backing_bank x e (0x11b808+16*i) (by omega),
      and_self]

#print axioms Execution.store

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
