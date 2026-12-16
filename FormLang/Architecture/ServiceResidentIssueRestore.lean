import FormLang.Architecture.ServiceResidentIssueRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

theorem restore {x : XSt} {i m : Nat} (t : Text x.m.mem) (hi : i < 16)
    (sp : x.r RSP = 0x11af90) (a : x.m.mem 0x11af98 = 0) (b : x.m.mem 0x11afa0 = i)
    (si : x.r 6 = data i) (r8 : x.r 8 = 1) (r9 : x.r 9 = m) (small : m ≤ 1) :
    ∃ y : XSt, Trail i 6 ⟨0x11e66c,x⟩ ⟨0x11e682,y⟩ ∧ y.m.mem = x.m.mem ∧
      y.r 0 = x.r 2 ∧ y.r 1 = data i ∧ y.r 2 = i ∧ y.r 6 = 1 ∧ y.r 8 = m ∧ y.r 9 = 0 := by
  let u := x.set 0 (x.r 2)
  let v := u.set 1 (u.r 6)
  let w := get v (stack v 16) 2
  let z := w.set 6 (w.r 8 % 2^32)
  let q := z.set 8 (z.r 9 % 2^32)
  let y := get q (stack q 8) 9
  have owner : stack v 16 = 0x11afa0 := by
    change (x.r RSP + 16) % 2^64 = _
    rw [sp]
  have nine : stack q 8 = 0x11af98 := by
    change (x.r RSP + 8) % 2^64 = _
    rw [sp]
  refine ⟨y,?_,rfl,rfl,si,?_,?_,?_,?_⟩
  · have h₁ := Issue.fire (i := i) (x := x) (at_11e66c t) (by decide) trivial
    have h₂ := Issue.fire (i := i) (x := u) (at_11e66f t) (by decide) trivial
    have h₃ := Issue.fire (i := i) (x := v) (at_11e672 t) (by decide) owner
    have h₄ := Issue.fire (i := i) (x := w) (at_11e677 t) (by decide) trivial
    have h₅ := Issue.fire (i := i) (x := z) (at_11e67a t) (by decide) trivial
    have h₆ := Issue.fire (i := i) (x := q) (at_11e67d t) (by decide) nine
    exact h₁.join (h₂.join (h₃.join (h₄.join (h₅.join h₆))))
  · change x.m.mem (stack v 16) % 2^64 = i
    rw [owner,b,Nat.mod_eq_of_lt (by omega)]
  · change x.r 8 % 2^32 = 1
    rw [r8]
  · change x.r 9 % 2^32 = m
    rw [r9,Nat.mod_eq_of_lt (by omega)]
  · change x.m.mem (stack q 8) % 2^64 = 0
    rw [nine,a]

#print axioms restore

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
