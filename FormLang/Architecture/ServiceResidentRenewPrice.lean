import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)

theorem silence (i count : Nat) :
    Traffic.Walk (fun _ => 0) i (Traffic.send (done count)) (i+1000000) false [] ∧
    Done.bill (fun _ => 0) i (i+1000000) false 0 = 8000012 := by
  constructor
  · rw [done, show "DONE".toUTF8.toList = [68, 79, 78, 69] by decide +kernel, Traffic.send, List.cons_append, List.map_cons]
    apply Traffic.Walk.stop
    exact (Traffic.timeout rfl (fun _ _ => ⟨rfl, rfl⟩))
  · rw [Done.bill, Nat.add_sub_cancel_left]
    decide

theorem error (i count : Nat) :
    Traffic.Walk (fun _ => 0x23) i (Traffic.send (done count)) (i+1) false [] ∧
    Done.bill (fun _ => 0x23) i (i+1) false 0 = 17 := by
  constructor
  · rw [done, show "DONE".toUTF8.toList = [68, 79, 78, 69] by decide +kernel, Traffic.send, List.cons_append, List.map_cons]
    apply Traffic.Walk.stop
    exact (Traffic.errored (i := i) (n := 0)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) (by decide) (fun _ => by decide))
  · rw [Done.bill, Nat.add_sub_cancel_left]
    decide

theorem charge {st i j ok ops count}
    (p : Traffic.Walk st i (Traffic.send (done count)) j ok ops) :
    (ok = true → 181 ≤ Done.bill st i j ok ops.length ∧ Done.bill st i j ok ops.length ≤ 96000085) ∧
    (ok = false → 17 ≤ Done.bill st i j ok ops.length ∧ Done.bill st i j ok ops.length ≤ 96000079) := by
  obtain ⟨yes, no⟩ := Done.bound p
  exact ⟨fun h => ⟨(yes h).2.1, (yes h).2.2.1⟩, fun h => (no h).2⟩

#print axioms silence
#print axioms error
#print axioms charge

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
