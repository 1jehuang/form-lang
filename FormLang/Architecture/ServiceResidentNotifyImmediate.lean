import FormLang.Architecture.ServiceResidentNotifyOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

private theorem readyWalk (bs : List UInt8) (i : Nat) :
    Traffic.Walk (fun _ => 0x20) i (Traffic.send bs) (i+bs.length) true (Traffic.send bs) := by
  induction bs generalizing i with
  | nil => exact .done i
  | cons b bs ih =>
    rw [List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega]
    exact .move (Traffic.ready (n := 0) (by intro k h; omega) (by simp [Traffic.Ready, Traffic.Op.transmit] <;> decide)
      (by intros; decide)) (ih (i+1))

private theorem payloadSize (count : Nat) : (payload count).length = 12 := by
  rw [payload, List.length_append, show "NEXT".toUTF8.toList.length = 4 by decide +kernel]
  rfl

theorem immediate (i count : Nat) : ∃ st,
    Traffic.Walk st i (Traffic.send (payload count)) (i+12) true (Traffic.send (payload count)) ∧
    bill st i (i+12) true (Traffic.send (payload count)).length = 173 := by
  refine ⟨fun _ => 0x20, ?_, ?_⟩
  · simpa only [payloadSize] using readyWalk (payload count) i
  · rw [Traffic.send, List.length_map, payloadSize, bill, Nat.add_sub_cancel_left]
    rfl

theorem first_error (i count : Nat) : ∃ st,
    Traffic.Walk st i (Traffic.send (payload count)) (i+1) false [] ∧
    bill st i (i+1) false 0 = 8 := by
  refine ⟨fun _ => 2, ?_, ?_⟩
  · have h := payloadSize count
    cases e : payload count with
    | nil => rw [e] at h; contradiction
    | cons b bs => exact .stop (Traffic.errored (n := 0) (by intro k hk; omega) (by decide) (by intros; decide))
  · rw [bill, Nat.add_sub_cancel_left]
    rfl

theorem silence (i count : Nat) : ∃ st,
    Traffic.Walk st i (Traffic.send (payload count)) (i+1000000) false [] ∧
    bill st i (i+1000000) false 0 = 8000003 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · have h := payloadSize count
    cases e : payload count with
    | nil => rw [e] at h; contradiction
    | cons b bs => exact .stop (Traffic.timeout rfl (by simp [Traffic.Quiet, Traffic.Op.transmit] <;> decide))
  · rw [bill, Nat.add_sub_cancel_left]
    rfl

#print axioms immediate
#print axioms first_error
#print axioms silence
end FormLang.Architecture.ServiceResidentWitnessElf.Notify
