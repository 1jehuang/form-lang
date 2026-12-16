import FormLang.Architecture.ServiceResidentPacketPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem bill_cons (e : Sys.KResident.Entry) (es : List Sys.KResident.Entry) :
    bill (e :: es) = charge e.frame + bill es := by
  simp only [bill, List.map_cons, List.sum_cons]

private theorem charge_bounds (f : Sys.KServiceSession.Frame) :
    15 ≤ charge f ∧ charge f ≤ 27 := by
  simp only [charge]
  split <;> first | decide | (split <;> decide)

theorem bill_append (a b : List Sys.KResident.Entry) : bill (a ++ b) = bill a + bill b := by
  induction a with
  | nil => simp [bill]
  | cons e es ih => rw [List.cons_append, bill_cons, ih, bill_cons, Nat.add_assoc]

/-- Instruction counts in the fixed resident projection, not hardware cycles. -/
theorem bounds (es : List Sys.KResident.Entry) :
    15 * es.length ≤ bill es ∧ bill es ≤ 27 * es.length := by
  induction es with
  | nil => simp [bill]
  | cons e es ih =>
    rw [bill_cons, List.length_cons]
    have := charge_bounds e.frame
    omega

theorem maximum (es : List Sys.KResident.Entry) :
    bill es = 27 * es.length ↔ ∀ e ∈ es, charge e.frame = 27 := by
  induction es with
  | nil => simp [bill]
  | cons e es ih =>
    rw [bill_cons, List.length_cons, List.forall_mem_cons, ← ih]
    have h := (charge_bounds e.frame).2
    have ht := (bounds es).2
    omega

#print axioms bill_append
#print axioms bounds
#print axioms maximum

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
