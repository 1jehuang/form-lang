import FormLang.Architecture.ServiceResidentDeclineFault
import FormLang.Architecture.ServiceResidentSubmitRefuse

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- In the fixed resident projection a failed length poll leaves just the
successfully received prefix in the row. -/
theorem interrupted_length {st d : Status} {c : Core} {i k j cx : Nat} {xs : Bytes} {v : UInt8}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (empty : Scrub.Low.byte c.base (c.di-3) = 0) (lt : xs.length < 2)
    (w : Walk st i (receive xs) k true (receive xs)) (src : Follows d c.rx (receive xs))
    (p : Poll st k (.rx v) j false) :
    ∃ u z, z ≤ 15+8*(j-i) ∧ At st d z c 0x11e4d4 i cx u 0x11e450 j cx ∧
      u.base = write c.base (c.di-2) xs ∧ u.rx = c.rx+xs.length ∧ u.sp = c.sp := by
  have start := vacant (st := st) (d := d) (i := i) (cx := cx) t lo hi empty
  match xs with
  | [] =>
    cases w
    obtain ⟨_,_,n,bound,fail,_⟩ := refuse (c := {c with si := 1000000})
      (d := d) (cx := cx) .low t bx rfl p
    exact ⟨_,_,by omega,start.join fail,rfl,rfl,rfl⟩
  | [a] =>
    obtain ⟨m,im,q,byte,tail,_⟩ := uncons w src
    cases tail
    let u := {c with si := 1000000-(k-i-1)}
    let y := {c with base := store c.base (c.di-2) (d c.rx), rx := c.rx+1, si := 1000000}
    have hit := (wait (c := {c with si := 1000000}) (d := d) (cx := cx) .low t bx rfl q).2.2
    have put := low (st := st) (d := d) (i := k) (cx := cx) (c := u) t data lo hi
    obtain ⟨mj,_,n,bound,fail,_⟩ := refuse (c := y) (d := d) (cx := cx) .high (put.text t) bx rfl p
    exact ⟨_,_,by omega,((start.join hit).join put).join fail,by rw [← byte]; rfl,rfl,rfl⟩
  | _::_::_ => simp only [List.length_cons] at lt; omega

#print axioms interrupted_length

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
