import FormLang.Architecture.ServiceResidentNotifyBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

private theorem size (count : Nat) : (payload count).length = 12 := by
  rw [payload, List.length_append, show "NEXT".toUTF8.toList.length = 4 by decide +kernel]
  rfl

private def late (i endAt : Nat) : Status := fun j =>
  if j < endAt ∧ (j-i)%1000000 = 999999 then 0x20 else 0

private theorem delayed (i endAt : Nat) (bs : List UInt8) (j : Nat) (le : i ≤ j)
    (align : (j-i)%1000000 = 0) (finish : j + bs.length*1000000 = endAt) :
    Traffic.Walk (late i endAt) j (Traffic.send bs) endAt true (Traffic.send bs) := by
  induction bs generalizing j with
  | nil => simp at finish; subst endAt; exact .done j
  | cons b bs ih =>
    rw [List.length_cons] at finish
    simp only [Traffic.send, List.map_cons]
    refine Traffic.Walk.move (Traffic.ready (n := 999999) ?_ ?_ (by intro; decide))
      (ih (j+999999+1) (by omega) (by omega) (by omega))
    · intro k hk
      rw [late, ite_eq_right (by omega), Traffic.Op.transmit]
      decide
    · unfold Traffic.Ready
      rw [late, ite_eq_left (by omega), Traffic.Op.transmit]
      decide

theorem slowest (i count : Nat) :
    ∃ st, Traffic.Walk st i (Traffic.send (payload count)) (i+12000000) true
      (Traffic.send (payload count)) ∧
      bill st i (i+12000000) true (Traffic.send (payload count)).length = 96000077 := by
  refine ⟨late i (i+12000000), delayed _ _ _ _ (Nat.le_refl _) (by omega) (by rw [size]), ?_⟩
  rw [Traffic.send, List.length_map, size, bill, Nat.add_sub_cancel_left]
  rfl

theorem expired (i count : Nat) :
    ∃ st ops, Traffic.Walk st i (Traffic.send (payload count)) (i+12000000) false ops ∧
      ops.length = 11 ∧ bill st i (i+12000000) false ops.length = 96000070 := by
  have stop : Traffic.Walk (late i (i+11000000)) (i+11000000)
      (Traffic.send ((payload count).drop 11)) (i+12000000) false [] := by
    have len : ((payload count).drop 11).length = 1 := by rw [List.length_drop, size]
    cases eq : (payload count).drop 11 with
    | nil => rw [eq] at len; contradiction
    | cons b bs =>
      rw [show i+12000000 = i+11000000+1000000 by omega]
      apply Traffic.Walk.stop
      apply Traffic.timeout rfl
      intro k _
      rw [late, ite_eq_right (by omega), Traffic.Op.transmit]
      decide
  have eleven : ((payload count).take 11).length = 11 := by rw [List.length_take, size]; decide
  refine ⟨late i (i+11000000), Traffic.send ((payload count).take 11), ?_, ?_⟩
  · have path := (delayed i (i+11000000) ((payload count).take 11) i (Nat.le_refl _)
      (by omega) (by rw [eleven])).append stop
    rw [List.append_nil, Traffic.send, Traffic.send, ← List.map_append, List.take_append_drop] at path
    exact path
  · have silent : late i (i+11000000) (i+12000000-1) = 0 := ite_eq_right (by omega)
    rw [Traffic.send, List.length_map, eleven, bill, Nat.add_sub_cancel_left, silent]
    exact ⟨rfl, rfl⟩

#print axioms slowest
#print axioms expired
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
