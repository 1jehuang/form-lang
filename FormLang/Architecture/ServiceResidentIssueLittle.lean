import FormLang.Architecture.ServiceResidentIssueWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)

theorem little_fit (x : XSt) (a n : Nat) : Admission.little 8 x a n < 256^n := by
  induction n generalizing a with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Admission.little, Nat.pow_succ 256 n, show 2^8 = 256 by rfl]
    have := ih (a+1)
    have := Packet.octet_lt x a
    omega

theorem little_next (x : XSt) (a n : Nat) :
    Admission.little 8 x a (n+1) = Admission.little 8 x a n + 256^n * byte x (a+n) := by
  induction n generalizing a with
  | zero => simp [Admission.little]
  | succ n ih =>
    rw [Admission.little, ih, Admission.little.eq_2 8 x a n, Nat.mul_add, ← Nat.add_assoc,
      ← Nat.mul_assoc, Nat.pow_succ 256 n, Nat.mul_comm (256^n), show a+1+n = a+(n+1) by omega]

theorem merge (x : XSt) (a n : Nat) (h : n < 8) :
    (Admission.little 8 x a n ||| ((byte x (a+n) <<< ((8*n)%64)) % 2^64)) % 2^64 =
      Admission.little 8 x a (n+1) := by
  have full : Admission.little 8 x a (n+1) < 2^64 :=
    Nat.lt_of_lt_of_le (little_fit x a _) (Nat.pow_le_pow_right (by decide : 256 > 0) (show n+1 ≤ 8 from h))
  have high := full
  rw [little_next] at high
  have low : Admission.little 8 x a n < 2^(8*n) := by
    rw [Nat.pow_mul]
    exact little_fit x a n
  rw [Nat.mod_eq_of_lt (show 8*n < 64 by omega), Nat.shiftLeft_eq, Nat.mul_comm (byte _ _),
    Nat.mod_eq_of_lt (show 2^(8*n) * byte x (a+n) < 2^64 by
      rw [Nat.pow_mul]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) high),
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt low, Nat.add_comm, Nat.pow_mul,
    show 2^8 = 256 by rfl, ← little_next, Nat.mod_eq_of_lt full]

#print axioms little_fit
#print axioms little_next
#print axioms merge

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
