import FormLang.Architecture.ServiceResidentMaskContract
import FormLang.Architecture.ServiceResidentDoneBill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done

open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem sendNow (i : Nat) (bs : List UInt8) :
    Traffic.Walk (fun _ => 0x21) i (Traffic.send bs) (i + bs.length) true (Traffic.send bs) := by
  induction bs generalizing i with
  | nil => exact .done i
  | cons b bs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm i bs.length 1]
    simp only [Traffic.send, List.map_cons] at ih ⊢
    refine .move (j := i + 1) ?_ (ih (i + 1))
    apply Traffic.ready (n := 0) (i := i)
    · exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    · simp only [Traffic.Ready, Traffic.Op.transmit]; decide
    · intro; decide

/-- One poll per transmitted byte in the fixed 64-bit resident projection. -/
theorem now (i count : Nat) :
    Traffic.Walk (fun _ => 0x21) i (Traffic.send (done count)) (i+12) true
      (Traffic.send (done count)) := by
  have len : (done count).length = 12 := by
    rw [done, List.length_append, show "DONE".toUTF8.toList.length = 4 by decide +kernel]
    rfl
  simpa only [len] using sendNow i (done count)

theorem minimum (i count : Nat) :
    bill (fun _ => 0x21) i (i+12) true (Traffic.send (done count)).length = 181 :=
  ((bound (now i count)).1 rfl).2.2.2.mpr rfl

#print axioms now
#print axioms minimum

end FormLang.Architecture.ServiceResidentWitnessElf.Done
