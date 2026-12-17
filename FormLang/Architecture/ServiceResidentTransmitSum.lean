import FormLang.Architecture.ServiceResidentTransmitTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)

private theorem pollLE {st i op j ok} (h : Traffic.Poll st i op j ok) : i ≤ j := by
  unfold Traffic.Poll at h
  split at h
  · obtain ⟨n, rfl, _⟩ := h; omega
  · generalize (Traffic.uart op.transmit).limit = fuel at h
    induction fuel generalizing i with
    | zero => exact Nat.le_of_eq (Prod.mk.inj h).1
    | succ fuel ih =>
      rw [ServicePilotSerial.transfer] at h
      split at h
      · exact Nat.le_of_lt (Nat.le_of_eq (Prod.mk.inj h).1)
      generalize (if op.transmit then (0x20 : UInt8) else 1) = mask at h
      split at h
      · exact Nat.le_of_lt (Nat.le_of_eq (Prod.mk.inj h).1)
      exact Nat.le_of_lt (ih h)

private theorem walkLE {st i ops j ok xs} (w : Traffic.Walk st i ops j ok xs) : i ≤ j := by
  induction w with
  | done => exact Nat.le_refl _
  | stop h => exact pollLE h
  | move h _ ih => exact Nat.le_trans (pollLE h) ih

/-- Disjoint send intervals in the fixed 64-bit resident projection. -/
theorem Timed.price {nonce st j ops i es slots} (t : Timed nonce st j ops i es slots) :
    slots.length = es.length ∧ 489*es.length ≤ (slots.map Slot.cost).sum ∧
    (slots.map Slot.cost).sum ≤ 280000209*es.length ∧
    (slots.map Slot.cost).sum ≤ 8*(j-i)+209*es.length := by
  induction t with
  | nil => simp
  | @cons i a e es as' start v _ ih =>
    obtain ⟨_, full, lo, hi⟩ := sent v.tx
    have size := (full.mp rfl).trans (e.length nonce).2
    simp only [ite_true, Nat.add_zero, size] at lo hi
    have ack := walkLE v.ack
    obtain ⟨rest, _, post⟩ := v.post
    have finish := walkLE post
    simp only [List.length_cons, List.map_cons, List.sum_cons, Slot.cost]
    omega

#print axioms Timed.price
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
