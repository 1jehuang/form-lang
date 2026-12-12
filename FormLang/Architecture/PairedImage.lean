import FormLang.Architecture.BootPair
import FormLang.Backend.X64Dispatch
import FormLang.Backend.X64Invoke
import FormLang.Backend.X64Scrub
import FormLang.Sys.KAdmissionX64

/-! The external envelope pin fixes the loader map, section extents, ABI shim
and offsets. This check additionally compares all nine linked Form functions
against the certified build on the same bytes used for translation and slots. -/
namespace FormLang.Architecture.PairedImage
open Sys Backend.X64

abbrev Block := Nat × Except String ByteArray

def blocks : List Block := [
  (0x1640, .ok ⟨Dispatch.expected.toArray⟩),
  (0x19050, .ok ⟨Invoke.expected.toArray⟩),
  (0x1cb0, encodeAll Scrub.reset),
  (0x1690, KAdmission.admissionBytes ⟨0, by decide⟩ false .dispatch),
  (0x19a0, KAdmission.admissionBytes ⟨1, by decide⟩ false .dispatch),
  (0x18000, KAdmission.admissionBytes ⟨0, by decide⟩ false .finish),
  (0x18310, KAdmission.admissionBytes ⟨0, by decide⟩ false .reserve),
  (0x18620, KAdmission.admissionBytes ⟨1, by decide⟩ false .finish),
  (0x18930, KAdmission.admissionBytes ⟨1, by decide⟩ false .reserve)]

def matchesBlock (b : ByteArray) (entry : Block) : Bool :=
  match entry.2 with
  | .error _ => false
  | .ok bytes => bytes.size != 0 && b.extract entry.1 (entry.1 + bytes.size) == bytes

def accept (b : ByteArray) := KBootPages.accept b && BootPair.check b && blocks.all (matchesBlock b)

theorem linked {b : ByteArray} (h : accept b = true) (off : Nat) (src : Except String ByteArray)
    (included : (off,src) ∈ blocks) : ∃ bytes, src = .ok bytes ∧ bytes.size ≠ 0 ∧
      b.extract off (off + bytes.size) = bytes := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true] at h
  have step := h.2 _ included
  cases src with
  | error => exact False.elim (Bool.false_ne_true step)
  | ok bytes =>
    refine ⟨bytes, rfl, ?_⟩
    simpa [matchesBlock] using step

theorem initialization {b : ByteArray} (h : accept b = true) (regs : Nat → Nat) :
    Concurrent.Init BootPair.system ⟨regs, BootPair.initialWord b⟩ ∧
    ∀ i, BootPair.initialWord b (BootPair.slot i + 2) = BootPair.token (!i) :=
  BootPair.initialized (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2 regs

theorem confinement {b : ByteArray} (h : accept b = true) (t : KBootPages.Tenant)
    (k : KBootPages.Access) (v p : Nat)
    (w : KBootPages.Walk b (KBootPages.jobCR3 b t / 4096) k v p) :
    ¬ KBootPages.privateByte (KBootPages.peer t) p :=
  KBootPages.linked_no_cross (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 t k v p w
end FormLang.Architecture.PairedImage
