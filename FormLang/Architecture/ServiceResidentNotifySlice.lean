import FormLang.Architecture.ServiceResidentNotifyView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
variable {origin y : XSt} {count : Nat} {st : Status} {i r j : Nat} {out : List UInt8}
  {ok : Bool} {ops : List Traffic.Op} {t : S}

theorem Outcome.record (p : Outcome origin y count st i r out j ok ops t) :
    ops.map Traffic.Op.byte = (payload count).take ops.length ∧
    i ≤ j ∧ j ≤ i+12000000 ∧ ops.length ≤ 12 ∧ (ok = true ↔ ops.length = 12) := by
  obtain ⟨sent,full,lo,hi⟩ := Transmit.sent p.walk
  rw [length] at full
  have size := congrArg List.length sent
  simp only [Traffic.send,List.length_map,List.length_take,length] at size
  refine ⟨?_,by omega,?_,by omega,full⟩
  · conv => lhs; rw [sent]
    simp [Traffic.send,List.map_map,Function.comp_def,Traffic.Op.byte]
  · have calls : ops.length + (if ok then 0 else 1) ≤ 12 := by
      split
      · omega
      · rename_i fail
        have := mt full.mpr fail
        omega
    exact Nat.le_trans hi (Nat.add_le_add_left (Nat.mul_le_mul_left 1000000 calls) i)

theorem target_view (ie : Bool) (v : S) (left : Nat) :
    snapshot (target ie v) = some ⟨v.reads,v.rx,v.sent,machine v⟩ ∧ cleanup left (target ie v) := by
  rw [target]
  split
  · next pc =>
    have off : v.pc ≠ 0x1003da := by omega
    rw [Done.hand,ite_eq_right off]
    exact ⟨rfl,trivial⟩
  · exact ⟨rfl,trivial⟩

theorem Outcome.slice (p : Outcome origin y count st i r out j ok ops t)
    {k v} (h : run st k (entry y i r out) = some v) (ie : Bool) (left : Nat) :
    Slice origin y count ie st i r out k left (target ie v) ⟨v.reads,v.rx,v.sent,machine v⟩ := by
  obtain ⟨_,base,_,rx,lo,hi,⟨xs,ys,pre,post⟩,_,replay⟩ := p.cut h
  obtain ⟨record,_,top,size,_⟩ := p.record
  have eq := record.symm.trans post
  have le : xs.length ≤ ops.length := by
    have := congrArg List.length eq
    simp only [List.length_take,List.length_append] at this
    omega
  have take := congrArg (List.take xs.length) eq
  rw [List.take_take,Nat.min_eq_left le,List.take_left] at take
  obtain ⟨seen,wipe⟩ := target_view ie v left
  refine ⟨seen,⟨lo,Nat.le_trans hi top⟩,rx,⟨xs.length,Nat.le_trans le size,?_⟩,?_,wipe,?_⟩
  · exact pre.trans (congrArg (out ++ ·) take.symm)
  · change v.base.m.mem = y.m.mem
    rw [base]
  · intro u w irq hs
    exact drive_send (replay u hs).1 origin ie w irq

#print axioms Outcome.record
#print axioms target_view
#print axioms Outcome.slice

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
