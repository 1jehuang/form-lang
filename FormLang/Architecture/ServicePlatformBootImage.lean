import FormLang.Architecture.ServiceLoader

/-! Exact staged file check and random-access projection of the fixed SERVICE
PT_LOAD layout. Holes retain the caller's initial memory. -/
namespace FormLang.Architecture.ServicePlatformBootImage
open BootByteWalk Backend.X64ShippedAccept

/-- At most four range tests per read, independent of segment lengths. -/
def load (b : ByteArray) (initial : Bytes) : Bytes := fun a =>
  if 0x200000 ≤ a ∧ a < 0x2001c2 then b[0x19000+(a-0x200000)]?.getD 0
  else if 0x117000 ≤ a ∧ a < 0x117c39 then b[0x18000+(a-0x117000)]?.getD 0
  else if 0x101000 ≤ a ∧ a < 0x117000 then b[0x2000+(a-0x101000)]?.getD 0
  else if 0x100000 ≤ a ∧ a < 0x100db4 then b[0x1000+(a-0x100000)]?.getD 0
  else initial a

theorem loaded (initial : Bytes) : load staged initial = ServiceLoader.load staged initial :=
  funext fun a => (ServiceLoader.byte staged_receipt initial a).symm

def accepts (b : ByteArray) : Bool := b == staged

theorem accepted {b : ByteArray} : accepts b = true ↔ b = staged := beq_iff_eq

/-- One differing byte suffices, even outside the loaded segments. -/
theorem rejected {b : ByteArray} (i : Nat) (h : b[i]? ≠ staged[i]?) : accepts b = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact h (congrArg (fun bytes : ByteArray => bytes[i]?) (accepted.mp ok))

end FormLang.Architecture.ServicePlatformBootImage
