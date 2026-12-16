import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentEnrollCases
import FormLang.Architecture.ServiceResidentEnrollCopies

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked

variable {x : XSt} {p : Prime.S} {c : Core}

-- Both mask bytes share one scratch word in the fixed 64-bit projection.
private theorem mask_mem (di : c.di = 0x11afcc) (bs : Bytes) (le : bs.length ≤ 2)
    (k : Nat) (ne : k ≠ 0x11afc8) :
    (write c.base c.di bs).m.mem k = c.base.m.mem k := by
  apply write_frame
  intro q lo hi
  change k ≠ q - q % 8
  omega

theorem mask_back (a : Frame x p c) (bp : c.bp = x.r 5 % W64) (di : c.di = 0x11afcc)
    (bs : Bytes) (le : bs.length ≤ 2) : Back x p (Field.mask.copies c bs) := by
  rw [mask_copies]
  exact ⟨⟨⟨a.rbx, a.r12, (write_regs _ _ _ 13).trans a.r13,
    (write_regs _ _ _ 14).trans a.r14, a.r15⟩, a.sp,
    fun k h => (mask_mem di bs le k h.1).trans (a.mem k h),
    a.text.written (p := c.di) (bs := bs) (.inl (by omega))⟩, bp⟩

theorem mask_active (a : Frame x p c) (bp : c.bp = x.r 5 % W64) (di : c.di = 0x11afcc)
    (m : Nat) : let v := saved (Field.mask.copies c (putLE 2 m)) m
                Active x p v ∧ (∀ k, 0x11b400 ≤ k → v.base.m.mem k = c.base.m.mem k) := by
  have le : (putLE 2 m).length ≤ 2 := by simp [putLE_length]
  have b := mask_back a bp di _ le
  refine ⟨⟨⟨⟨b.rbx, b.r12, b.r13, b.r14, b.r15⟩, b.sp, ?_,
    b.text.spill (p := 0x11aff0) (by decide) (by decide) _⟩, ?_⟩, ?_⟩
  · intro k h
    simpa [saved, X86.upd, h.2.1] using b.mem k h
  · simp [saved, X86.upd, b.bp, W64]
  · intro k hk
    simp [saved, X86.upd, show k ≠ 0x11aff0 by omega, mask_copies,
      mask_mem di _ le k (by omega)]

#print axioms mask_back
#print axioms mask_active
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
