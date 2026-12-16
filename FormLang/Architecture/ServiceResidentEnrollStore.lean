import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollField
import FormLang.Architecture.ServiceResidentEnrollCopies

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

variable {x : XSt} {p : Prime.S} {c : Core}

/-- Packed writes only replace aligned cell keys, even for unaligned prefixes. -/
theorem Active.written (a : Active x p c) {k : Nat} (bs : Bytes)
    (lo : 0x11b800 ≤ k) (hi : k + bs.length ≤ 0x11b900) :
    Active x p {c with base := write c.base k bs} := by
  have keep (i : Nat) (h : i < 0x11b800 ∨ 0x11b900 ≤ i ∨ i % 8 ≠ 0) :
      (write c.base k bs).m.mem i = c.base.m.mem i := by
    apply write_frame
    intro q l u
    change i ≠ q - q % 8
    omega
  exact ⟨⟨⟨a.rbx, a.r12, (write_regs _ _ _ 13).trans a.r13,
    (write_regs _ _ _ 14).trans a.r14, a.r15⟩, a.sp,
    fun i h => (keep i h.2.2.2).trans (a.mem i h),
    a.text.written (Or.inr ⟨by omega, hi⟩)⟩, (keep _ (by decide)).trans a.saved⟩

theorem Active.copied (a : Active x p c) {q : Field} (late : q ≠ .mask) {n : Nat}
    (span : q.Span c n) (bs : Bytes) (le : bs.length ≤ n) : Active x p (q.copies c bs) := by
  cases q with
  | mask => contradiction
  | epoch =>
    by_cases e : bs = []
    · subst bs; exact a
    rw [epoch_copies _ _ e]
    unfold Field.Span at span
    have w := a.written bs (k := c.r8) span.1 (by omega)
    exact ⟨⟨⟨w.rbx, w.r12, w.r13, w.r14, w.r15⟩, w.sp, w.mem, w.text⟩, w.saved⟩
  | fuel =>
    rw [fuel_copies]
    unfold Field.Span at span
    have w := a.written bs (k := c.r11) span.1 (by omega)
    exact ⟨⟨⟨w.rbx, w.r12, w.r13, w.r14, w.r15⟩, w.sp, w.mem, w.text⟩, w.saved⟩
  | ready | echo =>
    rw [tx_copies _ rfl]
    exact ⟨⟨⟨a.rbx, a.r12, a.r13, a.r14, a.r15⟩, a.sp, a.mem, a.text⟩, a.saved⟩

#print axioms Active.written
#print axioms Active.copied

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
