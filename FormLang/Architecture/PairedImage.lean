import FormLang.Architecture.BootPair
import FormLang.Backend.X64Dispatch
import FormLang.Backend.X64Invoke
import FormLang.Backend.X64Scrub
import FormLang.Sys.KAdmissionX64

/-! The external envelope pin fixes the loader map, section extents, ABI shim
and offsets. This check additionally compares all nine linked Form functions
against the certified build and the paired dispatcher call site on those bytes. -/
namespace FormLang.Architecture.PairedImage
open Sys Backend.X64

abbrev Block := Nat × Except String ByteArray

/-- Long-mode paired SERVICE call site, from MOV next through JZ done.
Placement is fixed by the independently checked ELF envelope. -/
def callBytes : ByteArray := ⟨#[
  0xb9,0x30,0x11,0x10,0, 0x48,0xc1,0xef,3, 0x48,0xc1,0xee,3, 0x48,0xc1,0xe9,3,
  0xe8,0x1a,3,0,0, 0x48,0x8b,4,0x25,0x30,0x11,0x10,0,
  0x48,0x85,0xc0, 0x0f,0x84,0x0d,0x0d,0,0]⟩

def blocks : List Block := [
  (0x1640, .ok ⟨Dispatch.expected.toArray⟩),
  (0x19050, .ok ⟨Invoke.expected.toArray⟩),
  (0x1cb0, encodeAll Scrub.reset),
  (0x1690, KAdmission.admissionBytes ⟨0, by decide⟩ false .dispatch),
  (0x19a0, KAdmission.admissionBytes ⟨1, by decide⟩ false .dispatch),
  (0x18000, KAdmission.admissionBytes ⟨0, by decide⟩ false .finish),
  (0x18310, KAdmission.admissionBytes ⟨0, by decide⟩ false .reserve),
  (0x18620, KAdmission.admissionBytes ⟨1, by decide⟩ false .finish),
  (0x18930, KAdmission.admissionBytes ⟨1, by decide⟩ false .reserve),
  (0x1310, .ok callBytes)]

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

theorem dispatch_site {b : ByteArray} (h : accept b = true) :
    b.extract 0x1310 0x1337 = callBytes ∧
    b.extract 0x1640 (0x1640 + Dispatch.expected.length) = ⟨Dispatch.expected.toArray⟩ := by
  obtain ⟨_,eq,_,site⟩ := linked h 0x1310 (.ok callBytes) (by
    unfold blocks; repeat first | exact .head _ | apply List.Mem.tail)
  cases eq
  obtain ⟨_,eq,_,fn⟩ := linked h 0x1640 (.ok ⟨Dispatch.expected.toArray⟩) (.head _)
  cases eq
  exact ⟨site,fn⟩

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
