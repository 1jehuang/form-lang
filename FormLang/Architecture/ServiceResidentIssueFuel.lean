import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
private theorem readMem (x : XSt) (p : Nat) : (get x p 6).m.mem = x.m.mem := rfl

private theorem cmpMem (x : XSt) : (Gate.cmp x (x.r 6) (x.r 11)).m.mem = x.m.mem := rfl


/-- The unsigned comparison branches only for strictly insufficient fuel. -/
theorem balance {x : XSt} {i : Nat} (t : Text x.m.mem) (hi : i < 16)
    (dx : x.r 2 = 16*i) (fit : (account bankLayout x i).fuel < 2^64) :
    ∃ y : XSt, Trail i 3 ⟨0x11e6a6,x⟩
      ⟨if (account bankLayout x i).fuel < x.r 11 then 0x11e9b8 else 0x11e6b6,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 6 = (account bankLayout x i).fuel ∧
      ∀ r, r ≠ 6 → y.r r = x.r r := by
  let a := get x (fuelPtr x) 6
  let y := Gate.cmp a (a.r 6) (a.r 11)
  have ma : a.m.mem = x.m.mem := readMem x (fuelPtr x)
  have my : y.m.mem = x.m.mem := (cmpMem a).trans ma
  have addr := (address hi dx).2
  have fuel : a.r 6 = (account bankLayout x i).fuel := by
    change x.m.mem (fuelPtr x) % 2^64 = _
    rw [addr]
    exact Nat.mod_eq_of_lt fit
  refine ⟨y,?_,my,fuel,?_⟩
  · have s₁ : Trail i 1 ⟨0x11e6a6,x⟩ ⟨0x11e6ad,a⟩ :=
      Issue.fire (i := i) (x := x) (at_11e6a6 t) (by decide) addr
    have s₂ : Trail i 1 ⟨0x11e6ad,a⟩ ⟨0x11e6b0,y⟩ :=
      Issue.fire (i := i) (x := a) (at_11e6ad (ma.symm ▸ t : Text a.m.mem)) (by decide) trivial
    have s₃ : Trail i 1 ⟨0x11e6b0,y⟩
        ⟨if decide (a.r 6 < x.r 11) then 0x11e9b8 else 0x11e6b6,y⟩ :=
      Issue.fire (i := i) (x := y) (at_11e6b0 (my.symm ▸ t : Text y.m.mem)) (by decide) trivial
    simp only [fuel,decide_eq_true_eq] at s₃
    exact (s₁.join s₂).join s₃
  · intro r hr
    change (if r = 6 then x.m.mem (fuelPtr x) % 2^64 else x.r r) = _
    exact ite_eq_right hr

/-- Rejection clears status without a bank write or mode change. -/
theorem low {x : XSt} (t : Text x.m.mem) (i : Nat) :
    ∃ y : XSt, Trail i 2 ⟨0x11e9b8,x⟩ ⟨0x11e80a,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 6 = 0 ∧ y.r 8 = x.r 8 := by
  let y := x.set 6 0
  have my : y.m.mem = x.m.mem := rfl
  have s₁ : Trail i 1 ⟨0x11e9b8,x⟩ ⟨0x11e9ba,y⟩ :=
    Issue.fire (i := i) (x := x) (at_11e9b8 t) (by decide) trivial
  have s₂ := Issue.fire (i := i) (x := y) (at_11e9ba (my.symm ▸ t : Text y.m.mem)) (by decide) trivial
  simp only [act, Nat.reduceAdd, Nat.reduceSub] at s₂
  exact ⟨y,s₁.join s₂,my,rfl,rfl⟩

#print axioms balance
#print axioms low

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
