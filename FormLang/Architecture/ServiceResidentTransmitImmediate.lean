import FormLang.Architecture.ServiceResidentTransmitPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
private theorem immediate (bs : List UInt8) (i : Nat) :
    Traffic.Walk (fun _ => 0x20) i (Traffic.send bs) (i+bs.length) true (Traffic.send bs) := by
  induction bs generalizing i with
  | nil => exact .done i
  | cons b bs ih =>
    rw [List.length_cons, show i+(bs.length+1) = i+1+bs.length by omega]
    exact .move (Traffic.ready (n := 0) (by intro k h; omega) (by simp [Traffic.Ready, Traffic.Op.transmit] <;> decide)
      (by intros; decide)) (ih (i+1))

theorem now (v : XSt) (i : Nat) :
    Traffic.Walk (fun _ => 0x20) i (Traffic.send (Answer.record v)) (i+35) true
      (Traffic.send (Answer.record v)) ∧ bill (fun _ => 0x20) i (i+35) true 35 = 489 := by
  constructor
  · simpa only [length] using immediate (Answer.record v) i
  · simp only [bill, pulse, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl

theorem failed {st : Status} (v : XSt) (i : Nat) (r : st i &&& 0x1e ≠ 0) :
    Traffic.Walk st i (Traffic.send (Answer.record v)) (i+1) false [] ∧
      bill st i (i+1) false 0 = 8 := by
  constructor
  · have h := length v
    cases e : Answer.record v with
    | nil => rw [e] at h; contradiction
    | cons b bs => exact .stop (Traffic.errored (n := 0) (by intro k hk; omega) r (by intros; decide))
  · simp only [bill, pulse, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
      Nat.add_sub_cancel_left, r]
    rfl

theorem timeout (v : XSt) (i : Nat) :
    Traffic.Walk (fun _ => 0) i (Traffic.send (Answer.record v)) (i+1000000) false [] ∧
      bill (fun _ => 0) i (i+1000000) false 0 = 8000003 := by
  constructor
  · have h := length v
    cases e : Answer.record v with
    | nil => rw [e] at h; contradiction
    | cons b bs => exact .stop (Traffic.timeout rfl (by simp [Traffic.Quiet, Traffic.Op.transmit] <;> decide))
  · simp only [bill, pulse, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl

#print axioms now
#print axioms failed
#print axioms timeout
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
