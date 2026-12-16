import FormLang.Architecture.ServiceResidentSubmitHigh

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i cx n : Nat}

/-- Finish a bounded length after the low byte has been stored in live memory. -/
theorem length (t : Text c.base.m.mem) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0) (ok : n ≤ 268)
    (a : d c.rx = UInt8.ofNat n) (b : d (c.rx+1) = UInt8.ofNat (n/256)) (si : Nat) :
    let s := {c with base := store c.base (c.di-2) (d c.rx), rx := c.rx+1, si := si}
    let v := {c with base := write c.base (c.di-2) (putLE 2 n), rx := c.rx+2, si := si}
    At st d (11 + if n = 0 then 0 else 2) s 0x11e7b1 i cx
      (if n = 0 then v else {v with r8 := n, r11 := c.di})
      (if n = 0 then 0x11e51e else 0x11e7dd) i cx := by
  intro s v
  have live : Text s.base.m.mem := t.byte (p := c.di-2) (by omega) (by omega) (d c.rx)
  have decoded : Scrub.Low.byte s.base (s.di-2) + 256*(d s.rx).toNat = n := by
    dsimp only [s]
    rw [ServiceResidentPacked.byte_store, a, b]
    change n % 256 + 256 * (n / 256 % 256) = n
    omega
  have stored : store s.base (s.di-1) (d s.rx) = v.base := by
    dsimp only [s, v]
    rw [a, b, show c.di-1 = c.di-2+1 by omega]
    rfl
  have h := high (st := st) (d := d) (c := s) (i := i) (cx := cx) live data lo hi
  dsimp only at h
  rw [decoded, stored] at h
  by_cases empty : n = 0 <;>
    simp only [Nat.not_lt.mpr ok, false_or, empty, ite_true, ite_false] at h ⊢ <;> exact h

#print axioms length

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
