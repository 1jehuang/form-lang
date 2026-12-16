import FormLang.Architecture.ServiceResidentSubmitDefs
import FormLang.Architecture.ServiceResidentSubmitLead

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Isa

private theorem write_before (x : XSt) (p a : Nat) (bs : List UInt8)
    (before : p + bs.length ≤ a) :
    write (x.setM a 1) p bs = (write x p bs).setM a 1 := by
  induction bs generalizing x p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at before
    have ne : cell p ≠ a := by unfold cell; omega
    have swap : store (x.setM a 1) p b = (store x p b).setM a 1 := by
      unfold store
      rw [setM_mem, X86.upd, ite_eq_right ne]
      dsimp only [XSt.setM]
      congr 2
      funext q
      by_cases h : q = cell p
      · simp [X86.upd, h, ne]
      · simp [X86.upd, h]
    rw [write, write, swap, ih _ _ (by omega)]

theorem placed (x : XSt) (m i : Nat) (owner : i < 16) {bs : List UInt8}
    (size : bs.length ≤ 268) : place (mark x m i) i bs = mark (place x i bs) m i := by
  have commute (k : Nat) (hk : k ≤ 16) :
      place (mark x m k) i bs = mark (place x i bs) m k := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [mark_step, mark_step, ← ih (by omega)]
      split
      · unfold place
        apply write_before
        rw [ServiceResidentPacked.record_length]
        unfold base
        omega
      · rfl
  exact commute i (by omega)

theorem checked (x : XSt) (m i : Nat) (owner : i < 16) :
    Scrub.Low.byte (mark x m i) (base i) = Scrub.Low.byte x (base i) := by
  have frame (k : Nat) (hk : k ≤ 16) :
      Scrub.Low.byte (mark x m k) (base i) = Scrub.Low.byte x (base i) := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [mark_step, ← ih (by omega)]
      have ne : cell (base i) ≠ 0x600400 + 32*j := by unfold cell base; omega
      split <;> simp [Scrub.Low.byte, X86.upd, ne]
  exact frame i (by omega)

#print axioms placed
#print axioms checked

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
