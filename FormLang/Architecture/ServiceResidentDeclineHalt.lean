import FormLang.Architecture.ServiceResidentDeclineLong
import FormLang.Architecture.ServiceResidentDeclineFirst
import FormLang.Architecture.ServiceResidentDeclineShort
import FormLang.Architecture.ServiceResidentDeclineStub

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
/-- At any selected slot the only unfinished writes cover the sampled
length/payload prefix. The row tag is never included. -/
theorem Halt.branch {st d : Status} {i j : Nat} {xs : Bytes} {m pos : Nat} {c : Core}
    (bad : Halt st i j xs) (slot : Slot m pos c) (lt : pos < 16)
    (empty : Scrub.Low.byte c.base (base pos) = 0) (src : Follows d c.rx (receive xs)) :
    ∃ u n, n ≤ 36+15*xs.length+8*(j-i) ∧ At st d n c 0x11e4d4 i 0 u 0x11e450 j 0 ∧
      u.base = write c.base (base pos+1) xs ∧ u.rx = c.rx+xs.length ∧ u.sp = c.sp := by
  have ptr : c.di = 0x11c100+271*pos+3 := slot.ptr
  have lo : 0x11c103 ≤ c.di := by omega
  have hi : c.di+268 ≤ 0x11d1f0 := by omega
  have blank : Scrub.Low.byte c.base (c.di-3) = 0 := by rw [slot.ptr,Nat.add_sub_cancel]; exact empty
  rw [show base pos+1 = c.di-2 by rw [slot.ptr]; omega]
  cases bad with
  | poll short w p =>
    rcases short with less | ⟨n,ys,ok,lt,rfl⟩
    · obtain ⟨u,k,cost,rest⟩ := interrupted_length (cx := 0) slot.text slot.bx slot.data lo
        (by omega) blank less w src p
      exact ⟨u,k,by omega,rest⟩
    · obtain ⟨u,k,cost,rest⟩ := interrupted_body (cx := 0) slot.text slot.bx slot.data lo hi
        blank ok lt w src p
      exact ⟨u,k,by rw [List.length_append]; omega,rest⟩
  | wide large fit w =>
    obtain ⟨u,path,eq,rx,sp⟩ := oversize (cx := 0) slot.text slot.bx slot.data lo
      (by omega) blank large fit w src
    exact ⟨u,_,by omega,path,eq,by rw [putLE_length]; exact rx,sp⟩

#print axioms Halt.branch

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
