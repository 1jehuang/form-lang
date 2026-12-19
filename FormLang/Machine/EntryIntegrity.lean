import FormLang.Machine.PhysicalFetch

namespace FormLang.Machine.EntryIntegrity
open Proc

/-- Compare live bytes from the entry point up to, but excluding, `stop`. -/
def pristine (f : File) (m : RAM) (stop : Nat) : Bool :=
  let code := text f
  (List.range' 0x100000 (stop - 0x100000)).all fun a =>
    (m (UInt64.ofNat a)).toNat == code.byte a

theorem exact_check {f : File} {m : RAM} {stop : Nat} :
    pristine f m stop = true ↔ ∀ a : Nat, 0x100000 ≤ a → a < stop →
      (m (UInt64.ofNat a)).toNat = (text f).byte a := by
  simp only [pristine, List.all_eq_true, List.mem_range', beq_iff_eq, Nat.one_mul]
  constructor
  · intro h a lo hi
    exact h a ⟨a - 0x100000, by omega, by omega⟩
  · intro h a ha
    exact h a (by omega) (by omega)

theorem kept {f : File} {m : RAM} {stop : Nat} (h : PhysicalFetch.intact f m)
    (sz : stop ≤ (text f).limit) : pristine f m stop = true :=
  exact_check.mpr fun a lo hi => h a lo (Nat.lt_of_lt_of_le hi sz)

end FormLang.Machine.EntryIntegrity
