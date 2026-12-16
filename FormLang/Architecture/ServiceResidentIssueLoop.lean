import FormLang.Architecture.ServiceResidentIssueLoad

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
private theorem same {x y : XSt} (e : x.m.mem = y.m.mem) (a n : Nat) :
    Admission.little 8 x a n = Admission.little 8 y a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Admission.little,Admission.little,Packet.byte_eq e,ih]

/-- The RDX accumulator is exactly the low n bytes, including just before
and just after the last iteration. No assumption that the epoch matches. -/
theorem loop {x : XSt} {i : Nat} (t : Text x.m.mem) (hi : i < 16)
    (base : x.r 6 = data i) (di : x.r 7 = 0) (dx : x.r 2 = 0) (n : Nat) (le : n ≤ 8) :
    ∃ y : XSt, Trail i (7*n) ⟨0x11e651,x⟩ ⟨if n = 8 then 0x11e66c else 0x11e651,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 6 = data i ∧ y.r 7 = n ∧
      y.r 2 = Admission.little 8 x (data i) n ∧ y.r 8 = x.r 8 ∧ y.r 9 = x.r 9 := by
  induction n with
  | zero => exact ⟨x,rfl,rfl,base,di,dx,rfl,rfl⟩
  | succ n ih =>
    have lt := Nat.lt_of_succ_le le
    obtain ⟨y,p,mem,si,j,acc,r8,r9⟩ := ih (Nat.le_of_lt lt)
    rw [ite_eq_right (Nat.ne_of_lt lt)] at p
    have textY : Text y.m.mem := by rw [mem]; exact t
    rw [same mem.symm] at acc
    obtain ⟨z,q,mem',si',j',acc',r8',r9'⟩ := load_byte textY hi lt si j acc
    rw [Nat.mul_succ]
    exact ⟨z,p.join q,mem'.trans mem,si',j',acc'.trans (same mem _ _),
      r8'.trans r8,r9'.trans r9⟩

#print axioms loop

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
