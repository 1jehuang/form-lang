import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

-- These identities concern only the fixed 64-bit resident projection.
theorem mask_copies (c : Core) (bs : Bytes) :
    Field.mask.copies c bs = {c with
      di := c.di+bs.length, rx := c.rx+bs.length,
      base := write c.base c.di bs} := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [Field.copies, ih]
    simp only [Field.move, write, List.length_cons, Nat.add_assoc, Nat.one_add]

theorem epoch_copies (c : Core) (bs : Bytes) (ne : bs ≠ []) :
    Field.epoch.copies c bs = {c with
      r8 := c.r8+bs.length, r11 := c.r10, rx := c.rx+bs.length,
      base := write c.base c.r8 bs} := by
  induction bs generalizing c with
  | nil => contradiction
  | cons b bs ih =>
    by_cases h : bs = []
    · subst bs; rfl
    rw [Field.copies, ih _ h]
    simp only [Field.move, write, List.length_cons, Nat.add_assoc, Nat.one_add]

theorem fuel_copies (c : Core) (bs : Bytes) :
    Field.fuel.copies c bs = {c with
      r11 := c.r11+bs.length, rx := c.rx+bs.length,
      base := write c.base c.r11 bs} := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [Field.copies, ih]
    simp only [Field.move, write, List.length_cons, Nat.add_assoc, Nat.one_add]

theorem tx_copies (q : Field) (tx : q.tx = true) (c : Core) (bs : Bytes) :
    q.copies c bs = {c with
      r8 := c.r8+bs.length, sent := c.sent ++ bs} := by
  induction bs generalizing c with
  | nil => simp [Field.copies]
  | cons b bs ih =>
    rw [Field.copies, ih]
    cases q <;> simp [Field.tx, Field.move, Nat.add_assoc, Nat.one_add] at tx ⊢

#print axioms mask_copies
#print axioms epoch_copies
#print axioms fuel_copies
#print axioms tx_copies

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
