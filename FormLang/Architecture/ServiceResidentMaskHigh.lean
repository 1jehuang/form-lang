import FormLang.Architecture.ServiceResidentMaskDelay
import FormLang.Architecture.ServiceResidentMaskReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

/-- The first high-byte probe precedes initialization of the retry counter. -/
def later (c : Core) (n : Nat) : Core :=
  if n = 0 then c else {c with si := 1000000-n}

theorem high_ok {st d : Status} {i j : Nat} {c : Core} {v : UInt8}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (p : Poll st i (.rx v) j true) :
    let n := j-i-1
    0 < j-i ∧ j-i ≤ 1000000 ∧
      At st d (8*n + (if n = 0 then 6 else 9)) c 0x11e428 i 0 (later c n) 0x11e48f j 0 := by
  obtain ⟨n, lt, rfl, q, r⟩ := Nonce.success p
  refine ⟨by omega, by omega, ?_⟩
  rw [show i+n+1-i-1 = n by omega]
  by_cases h : n = 0
  · subst n
    exact seek t bx r
  have a := delay (d := d) t bx (by omega : 0 < n) (Nat.le_of_lt lt) q
  rw [ite_eq_right (Nat.ne_of_lt lt)] at a
  rw [ite_eq_right h, later, ite_eq_right h, show 8*n+9 = 8*n+3+6 by omega]
  exact a.join (retry t bx r)

theorem high_bad {st d : Status} {i j : Nat} {c : Core} {v : UInt8}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (p : Poll st i (.rx v) j false) :
    let n := j-i
    0 < n ∧ n ≤ 1000000 ∧ ∃ m k, m ≤ n ∧ k ≤ 8*n+3 ∧
      At st d k c 0x11e428 i 0 (later c m) 0x11e450 j 0 := by
  rcases Nonce.failure p with ⟨rfl, q, _⟩ | ⟨n, lt, rfl, q, bad⟩
  · refine ⟨by omega, by omega, 1000000, 8*1000000+3, by omega, by omega, ?_⟩
    exact delay t bx (by decide) (Nat.le_refl _) q
  · refine ⟨by omega, by omega, n, ?_⟩
    rw [Nat.add_sub_cancel] at bad
    by_cases h : n = 0
    · subst n
      refine ⟨4+2, by omega, by omega, ?_⟩
      exact (fault (cx := 0) t bx bad).join (clear t)
    refine ⟨8*n+3+4, by omega, by omega, ?_⟩
    have a := delay (d := d) t bx (by omega : 0 < n) (Nat.le_of_lt lt) q
    rw [ite_eq_right (Nat.ne_of_lt lt)] at a
    rw [later, ite_eq_right h]
    exact a.join (error t bx bad)

#print axioms high_ok
#print axioms high_bad

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
