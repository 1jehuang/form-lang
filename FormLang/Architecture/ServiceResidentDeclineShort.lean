import FormLang.Architecture.ServiceResidentDeclineBody
import FormLang.Architecture.ServiceResidentDeclineBefore
import FormLang.Architecture.ServiceResidentDeclineDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
/-- Unfinished payloads never store the tag or flag. A timeout has one
more failed probe, but the receive cursor counts only the stored prefix. -/
theorem interrupted_body {st d : Status} {c : Core} {i k j cx n : Nat} {xs : Bytes} {v : UInt8}
    (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di+268 ≤ 0x11d1f0) (empty : Scrub.Low.byte c.base (c.di-3) = 0)
    (ok : n ≤ 268) (lt : xs.length < n)
    (w : Walk st i (receive (putLE 2 n ++ xs)) k true (receive (putLE 2 n ++ xs)))
    (src : Follows d c.rx (receive (putLE 2 n ++ xs))) (p : Poll st k (.rx v) j false) :
    ∃ u z, z ≤ 36+15*xs.length+8*(j-i) ∧ At st d z c 0x11e4d4 i cx u 0x11e450 j cx ∧
      u.base = write c.base (c.di-2) (putLE 2 n ++ xs) ∧ u.rx = c.rx+(putLE 2 n ++ xs).length ∧
      u.sp = c.sp := by
  obtain ⟨l,il,lk,left,a,right,b⟩ := parts w src
  obtain ⟨si,entry⟩ := before_body (cx := cx) t bx data lo (by omega) empty (by omega) ok left a
  obtain ⟨u,z,cost,path,baseEq,rx,sp⟩ := unfinished (cx := cx) (entry.text t) bx data (show 0x11c100 ≤ c.di by omega)
    (show c.di+xs.length ≤ 0x11d1f0 by omega) (show c.di+xs.length < c.di+n by omega)
    (show c.di+n < 2^64 by omega) right b p
  have last := (ServiceResident.Abort.bounds rfl p).1
  rw [putLE_length] at il
  refine ⟨u,_,?_,entry.join path,?_,?_,sp⟩
  · omega
  · rw [ServiceResidentPacked.write_append, putLE_length, show c.di-2+2=c.di by omega]
    exact baseEq
  · rw [List.length_append,putLE_length,← Nat.add_assoc]
    exact rx

#print axioms interrupted_body

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
