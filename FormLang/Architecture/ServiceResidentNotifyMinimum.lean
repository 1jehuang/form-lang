import FormLang.Architecture.ServiceResidentNotifyGraft
import FormLang.Architecture.ServiceResidentNotifyImmediate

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

theorem Row.fast (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ u w s, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w 1232 (.send s) ∧ Mask.Start origin s ∧
      s.reads = a.first+64 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,s,y,prior,data,path,reads,rx⟩ := r.visit.fast
  rw [Advance.ticks] at path
  obtain ⟨new,tx,cost⟩ := Notify.immediate s.reads e.number
  obtain ⟨alt,b,pre,cycle,start,rd,recv,_⟩ := graft_success r path tx
  rw [cost] at cycle
  rw [reads, Nat.add_assoc] at rd
  exact ⟨alt,w,b,fun q h => (pre q (by omega)).trans (prior q h),data,cycle,start,rd,recv.trans rx⟩

theorem Row.first_error (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ u w s, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w 21599 (post (.scrub s (Done.last s false))) ∧
      s.reads = a.first+53 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,s,y,prior,data,path,reads,rx⟩ := r.visit.fast
  rw [Advance.ticks] at path
  obtain ⟨new,tx,cost⟩ := Notify.first_error s.reads e.number
  obtain ⟨alt,b,pre,cycle,rd,recv,_⟩ := graft_failure r path tx
  rw [List.length_nil, cost] at cycle
  rw [reads, Nat.add_assoc] at rd
  exact ⟨alt,w,b,fun q h => (pre q (by omega)).trans (prior q h),data,cycle,rd,recv.trans rx⟩

theorem Row.silence (r : Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) :
    ∃ u w s, (∀ q, q < a.first → u q = st q) ∧ (∀ q, q < Echo.cursor a → w q = d q) ∧
      Cycle r u w 8021594 (post (.scrub s (Done.last s false))) ∧
      s.reads = a.first+1000052 ∧ s.rx = Echo.cursor a+17 := by
  obtain ⟨u,w,s,y,prior,data,path,reads,rx⟩ := r.visit.fast
  rw [Advance.ticks] at path
  obtain ⟨new,tx,cost⟩ := Notify.silence s.reads e.number
  obtain ⟨alt,b,pre,cycle,rd,recv,_⟩ := graft_failure r path tx
  rw [List.length_nil, cost] at cycle
  rw [reads, Nat.add_assoc] at rd
  exact ⟨alt,w,b,fun q h => (pre q (by omega)).trans (prior q h),data,cycle,rd,recv.trans rx⟩

#print axioms Row.fast
#print axioms Row.first_error
#print axioms Row.silence
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
