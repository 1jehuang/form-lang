import FormLang.Architecture.ServiceResidentNotifyGraft
import FormLang.Architecture.ServiceResidentNotifyExtrema

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}

theorem Row.slowest (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ u w s, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w 512000747 (.send s) ∧ Mask.Start origin s ∧
      s.reads = a.first+64000000 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,_,s,_,_,prior,data,path,_,reads,_,rx,_⟩ := r.visit.sharp
  obtain ⟨_,tx,cost⟩ := Notify.slowest s.reads e.number
  obtain ⟨alt,b,pre,cycle,start,used,recv,_⟩ := graft_success r path tx
  rw [cost, Advance.ticks] at cycle
  exact ⟨alt,w,b,fun q h => (pre q (by rw [reads]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).trans (prior q h),
    fun q h => (data q h).1,cycle,start,by omega,recv.trans rx⟩

theorem Row.expired (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ u w s, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w 512021272 (post (.scrub s (Done.last s false))) ∧
      s.reads = a.first+64000000 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,_,s,_,_,prior,data,path,_,reads,_,rx,_⟩ := r.visit.sharp
  obtain ⟨_,_,tx,_,cost⟩ := Notify.expired s.reads e.number
  obtain ⟨alt,b,pre,cycle,used,recv,_⟩ := graft_failure r path tx
  rw [cost, Advance.ticks] at cycle
  exact ⟨alt,w,b,fun q h => (pre q (by rw [reads]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).trans (prior q h),
    fun q h => (data q h).1,cycle,by omega,recv.trans rx⟩

#print axioms Row.slowest
#print axioms Row.expired
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
