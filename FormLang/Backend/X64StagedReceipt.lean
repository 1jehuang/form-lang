import FormLang.Backend.X64ShippedAccept
import FormLang.Backend.X64Receipt

namespace FormLang.Backend.X64ShippedAccept
open FormLang.Backend.X64

/-- Check the receipt spans as lists, without materializing the full image. -/
private theorem receipt_of_view {image : ByteArray} (v : View image)
    (size : v.tree.len ≥ 0x191c2)
    (checks : Receipt.spans.all fun (off, bs) => sliceG v.tree.get? off bs.length == bs) :
    Receipt.accept image = true := by
  simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨by rw [v.size]; exact size, ?_⟩
  rintro ⟨off, bs⟩ mem
  have eq : sliceG v.tree.get? off bs.length = bs :=
    eq_of_beq (List.all_eq_true.mp checks _ mem)
  simp only [v.extract, Nat.add_sub_cancel_left, eq, beq_self_eq_true]

/-- The embedded staged image passes the linked reporting and job pointer checks. -/
theorem staged_receipt : Receipt.accept staged = true := by
  apply receipt_of_view stagedView <;> decide +kernel

end FormLang.Backend.X64ShippedAccept
