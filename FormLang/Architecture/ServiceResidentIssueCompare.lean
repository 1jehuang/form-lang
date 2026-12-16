import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)

private theorem frame (a : XSt) (p : Nat) :
    let y := Gate.cmp (touch a p) (a.r 0) (a.m.mem p % 2^64)
    y.m.mem = a.m.mem ∧ y.r = a.r := ⟨rfl,rfl⟩

theorem compare {x : XSt} {i : Nat} (t : Text x.m.mem) (hi : i < 16) (dx : x.r 2 = i)
    (fit : (account bankLayout x i).epoch < 2^64) :
    ∃ y : XSt, Trail i 3 ⟨0x11e68c,x⟩
      ⟨if x.r 0 = (account bankLayout x i).epoch then 0x11e69d else 0x11e805,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 2 = 16*i ∧ ∀ r, r ≠ 2 → y.r r = x.r r := by
  let a := x.set 2 (16*x.r 2 % 2^64)
  have stride : a.r 2 = 16*i := by
    change 16*x.r 2 % 2^64 = 16*i
    rw [dx,Nat.mod_eq_of_lt (by omega)]
  have addr := (address hi stride).1
  let y := Gate.cmp (touch a (epochPtr a)) (a.r 0) (a.m.mem (epochPtr a) % 2^64)
  have flag : (y.zf = true) = (x.r 0 = (account bankLayout x i).epoch) := by
    change (decide (x.r 0 = x.m.mem (epochPtr a) % 2^64) = true) = _
    rw [decide_eq_true_eq,addr]
    change (x.r 0 = (account bankLayout x i).epoch % 2^64) = _
    rw [Nat.mod_eq_of_lt fit]
  have regs : y.m.mem = x.m.mem ∧ y.r = a.r := frame a (epochPtr a)
  have ty : Text y.m.mem := regs.1.symm ▸ t
  refine ⟨y,?_,regs.1,?_,?_⟩
  · have h₁ := Issue.fire (i := i) (x := x) (at_11e68c t) (by decide) trivial
    have h₂ := Issue.fire (i := i) (x := a) (at_11e690 t) (by decide) addr
    have h₃ := Issue.fire (i := i) (x := y) (at_11e697 ty) (by decide) trivial
    change Trail i 1 ⟨0x11e697,y⟩ ⟨if y.zf then 0x11e69d else 0x11e805,y⟩ at h₃
    simp only [flag] at h₃
    exact h₁.join (h₂.join h₃)
  · rw [regs.2]; exact stride
  · intro r hr
    rw [regs.2]
    simp [a,XSt.set,XSt.r,X86.upd,hr]

#print axioms compare

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
