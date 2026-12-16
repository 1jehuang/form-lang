import FormLang.Architecture.ServiceResidentSubmitSize
import FormLang.Architecture.ServiceResidentSubmitOpening

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (receive Walk Poll)
open ServiceResident.Raw (Follows Oversize)

/-- A live oversized length reaches rejection after both length stores. -/
theorem oversize {st d : Status} {c : Core} {i j cx n : Nat}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (empty : Scrub.Low.byte c.base (c.di-3) = 0) (large : 268 < n) (width : n < 2^16)
    (w : Walk st i (receive (putLE 2 n)) j true (receive (putLE 2 n)))
    (src : Follows d c.rx (receive (putLE 2 n))) :
    ∃ u, At st d (30+8*(j-i-2)) c 0x11e4d4 i cx u 0x11e450 j cx ∧
      u.base = write c.base (c.di-2) (putLE 2 n) ∧ u.rx = c.rx+2 ∧ u.sp = c.sp := by
  obtain ⟨m,im,p,a,tail,rest⟩ := uncons (v := UInt8.ofNat n)
    (xs := [UInt8.ofNat (n/256)]) w src
  obtain ⟨k,mk,q,b,done,_⟩ := uncons tail rest
  cases done
  let u := {c with si := 1000000-(m-i-1)}
  let v := {c with base := store c.base (c.di-2) (d c.rx), rx := c.rx+1, si := 1000000}
  have z := vacant (st := st) (d := d) (i := i) (cx := cx) t lo hi empty
  have p₁ := (wait (c := {c with si := 1000000}) (d := d) (cx := cx) .low t bx rfl p).2.2
  have p₂ := low (st := st) (d := d) (i := m) (cx := cx) (c := u) t data lo hi
  have tv : Text v.base.m.mem := p₂.text t
  have p₃ := (wait (c := v) (d := d) (cx := cx) .high tv bx rfl q).2.2
  let s := {v with si := 1000000-(j-m-1)}
  have decoded : Scrub.Low.byte s.base (s.di-2) + 256*(d s.rx).toNat = n := by
    dsimp only [s]
    rw [ServiceResidentPacked.byte_store, a, b]
    change n % 256 + 256 * (n / 256 % 256) = n
    omega
  have stored : store s.base (s.di-1) (d s.rx) = write c.base (c.di-2) (putLE 2 n) := by
    dsimp only [s, v]
    rw [a, b, show c.di-1 = c.di-2+1 by omega]
    rfl
  have p₄ := high (st := st) (d := d) (c := s) (i := j) (cx := cx) tv data lo hi
  dsimp only at p₄
  rw [decoded, stored, ite_eq_left large, ite_eq_left (Or.inl large), ite_eq_left large] at p₄
  have h := (((z.join p₁).join p₂).join p₃).join p₄
  rw [show 30+8*(j-i-2) = 4+(8*(m-i-1)+6)+5+(8*(j-m-1)+6)+9 by omega]
  exact ⟨_, h, rfl, rfl, rfl⟩

#print axioms oversize

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
