import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

theorem sentinel {x : XSt} (t : Text x.m.mem) (i : Nat) :
    ∃ y : XSt, Trail i 2 ⟨0x11e682,x⟩
      ⟨if x.r 0 = 2^64-1 then 0x11e805 else 0x11e68c,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r = x.r := by
  let y := Gate.cmp x (x.r 0) (2^64-1)
  have flag : (y.zf = true) = (x.r 0 = 2^64-1) := by
    change (decide (x.r 0 = 2^64-1) = true) = _
    rw [decide_eq_true_eq]
  have a := Issue.fire (i := i) (x := x) (at_11e682 t) (by decide) trivial
  have b := Issue.fire (i := i) (x := y) (at_11e686 t) (by decide) trivial
  change Trail i 1 ⟨0x11e686,y⟩ ⟨if y.zf then 0x11e805 else 0x11e68c,y⟩ at b
  simp only [flag] at b
  exact ⟨y,a.join b,rfl,rfl⟩

theorem command {x : XSt} (t : Text x.m.mem) (i : Nat) (small : x.r 8 ≤ 1) :
    ∃ y : XSt, Trail i 2 ⟨0x11e69d,x⟩
      ⟨if x.r 8 = 0 then 0x11e6a6 else 0x11eb51,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r = x.r := by
  let y := Gate.cmp x (x.r 8 % 256) (0)
  have flag : (y.zf = true) = (x.r 8 = 0) := by
    change (decide (x.r 8 % 256 = 0) = true) = _
    rw [decide_eq_true_eq,Nat.mod_eq_of_lt (by omega)]
  have a := Issue.fire (i := i) (x := x) (at_11e69d t) (by decide) trivial
  have b := Issue.fire (i := i) (x := y) (at_11e6a0 t) (by decide) trivial
  change Trail i 1 ⟨0x11e6a0,y⟩ ⟨if y.zf then 0x11e6a6 else 0x11eb51,y⟩ at b
  simp only [flag] at b
  exact ⟨y,a.join b,rfl,rfl⟩

#print axioms sentinel
#print axioms command

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
