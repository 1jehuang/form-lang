import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

theorem bound {st i j ok ops count} (p : Traffic.Walk st i (Traffic.send (payload count)) j ok ops) :
    (ok = true → ops = Traffic.send (payload count) ∧ 173 ≤ bill st i j ok ops.length ∧
      bill st i j ok ops.length ≤ 96000077 ∧ (bill st i j ok ops.length = 173 ↔ j = i+12)) ∧
    (ok = false → ops.length < 12 ∧ 8 ≤ bill st i j ok ops.length ∧
      bill st i j ok ops.length ≤ 96000070) := by
  have fixed : Traffic.idles (Traffic.send (payload count)) = 0 := Traffic.send_fixed _
  have len : (Traffic.send (payload count)).length = 12 := by
    rw [Traffic.send, List.length_map, payload, List.length_append]
    have tag : "NEXT".toUTF8.toList.length = 4 := by decide +kernel
    rw [tag]
    rfl
  obtain ⟨_, _, _, walk, lo, hi, full⟩ := ServiceResident.Abort.finite st i _ fixed
  obtain ⟨rfl, rfl, rfl⟩ := walk.unique p
  constructor
  · rintro rfl
    refine ⟨full rfl, ?_⟩
    have size := (congrArg List.length (full rfl)).trans len
    simp only [bill, size, show 4 ≤ 12 by decide, ↓reduceIte] at lo hi ⊢
    omega
  · rintro rfl
    obtain ⟨_, _, _, splitAtOp, _⟩ := p.failed
    rw [splitAtOp, List.length_append, List.length_cons] at len
    simp only [bill, Bool.false_eq_true, ↓reduceIte] at lo hi ⊢
    split <;> split <;> omega

#print axioms bound

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
