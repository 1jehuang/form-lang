import FormLang.Architecture.ServiceResidentDeclineFault
import FormLang.Architecture.ServiceResidentSubmitSize

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- The two length reads alone suffice to enter the payload loop. -/
theorem before_body {st d : Status} {c : Core} {i j cx n : Nat}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (empty : Scrub.Low.byte c.base (c.di-3) = 0) (nz : 0 < n) (ok : n ≤ 268)
    (w : Walk st i (receive (putLE 2 n)) j true (receive (putLE 2 n)))
    (src : Follows d c.rx (receive (putLE 2 n))) :
    ∃ si, At st d (34+8*(j-i-2)) c 0x11e4d4 i cx
      {c with base := write c.base (c.di-2) (putLE 2 n), rx := c.rx+2, si := si, r8 := n, r11 := c.di}
      0x11e7dd j cx := by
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
  have p₄ := length (st := st) (i := j) (cx := cx) t data lo hi ok a b (1000000-(j-m-1))
  simp only [ite_eq_right (Nat.ne_of_gt nz)] at p₄
  have h := (((z.join p₁).join p₂).join p₃).join p₄
  rw [show 34+8*(j-i-2) = 4+(8*(m-i-1)+6)+5+(8*(j-m-1)+6)+(11+2) by omega]
  exact ⟨_, h⟩

#print axioms before_body

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
