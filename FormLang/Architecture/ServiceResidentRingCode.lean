import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Sys.KReadyX64Low
import FormLang.Sys.KReadyProgressResident

/-! Pin the caller of `form_ready` as well as its generated body. The resident
image check alone does not constrain the MOVs before the two CALLs or the
instructions consuming CUR. The extra windows cover those instructions, the
GP initialization, the batch mask and the relevant shadow-flag writes. They
are file checks, not an assumption that the controller reached these PCs. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Sys.KBootPages (le)
open Sys.KReady.X64 (program base addr)
open Sys.Kernel (CUR rec)
open ServiceResidentImage (offset target)

inductive Site where
  | probe
  | idle
  deriving DecidableEq

def Site.pc : Site → Nat
  | .probe => 0x11e54b
  | .idle => 0x11eb14

/-- The idle site has one extra five-byte spill after the EDI immediate. -/
def Site.args (s : Site) (b : ByteArray) : Nat × Nat :=
  let a := offset s.pc - (if s = .probe then 10 else 15)
  (le b (a+6) 4, le b (a+1) 4)

/-- MOV ESP, pilot_top. The call to resident_main consumes eight bytes,
then SUB RSP, 0x88 reserves its local frame. -/
def callerSP (b : ByteArray) := le b 0x1384 4 - 8 - le b 0x18268 4

def initBytes : ByteArray := ⟨#[
  0x48,0xc7,0,0,0,0,0, 0x48,0x83,0xc0,0x10, 0x48,0xc7,0x40,0xf8,0,0,0,0,
  0x48,0x3d,0,0x10,0x60,0, 0x75,0xe5,
  0x48,0xc7,4,0x25,0xe0,1,0x60,0,0x7c,0,0,0, 0xba,0x18,2,0x60,0, 0x31,0xc0]⟩

def linkBytes : ByteArray := ⟨#[
  0x83,0xc0,1, 0x48,0x83,0xc2,0x20, 0x89,0xc1, 0x83,0xe1,0x0f,
  0x48,0x8d,0x0c,0x8d,0x40,0,0,0, 0x48,0x89,0x4a,0xe0, 0x83,0xf8,0x10, 0x75,0xe3]⟩

def maskBytes : ByteArray := ⟨#[
  0x0f,0xb7,0x6c,0x24,0x3e, 0x44,0x89,0xf9, 0xf7,0xd1, 0x41,0x89,0xed,
  0x21,0xe9, 0x75,0xd4, 0x66,0x85,0xed, 0x0f,0x84,0xc9,4,0,0]⟩

def intakeBytes : ByteArray := ⟨#[
  0x41,0xba,0,4,0x60,0, 0x45,0x31,0xc9, 0x44,0x0f,0xa3,0xcd, 0x73,0x55]⟩

def probeBytes : ByteArray := ⟨#[
  0xc6,0x47,0xfd,1, 0x49,0xc7,2,1,0,0,0, 0x41,0x83,0xc1,1, 0x49,0x83,0xc2,0x20,
  0x48,0x81,0xc7,0x0f,1,0,0, 0x41,0x83,0xf9,0x10, 0x75,0x90, 0x41,0x89,0xce,
  0xbe,0x40,0,0,0, 0xbf,0x10,0,0,0, 0xe8,0xf0,6,0,0]⟩

/-- CMP RAX, load CUR, range and alignment tests, BT on R13W, check the
flag, then the actual indexed MOV at 0x11e5a1. -/
def guardBytes : ByteArray := ⟨#[
  0x48,0x83,0xf8,1, 0x0f,0x85,0x22,2,0,0, 0x48,0x8b,4,0x25,0xe0,1,0x60,0,
  0x48,0x8d,0x68,0xc0, 0x48,0x83,0xfd,0x3f, 0x0f,0x87,0x0c,2,0,0,
  0x49,0x89,0xc1, 0x41,0x83,0xe1,3, 0x0f,0x85,0xff,1,0,0, 0x48,0xc1,0xed,2,
  0x41,0x0f,0xb7,0xd5, 0x0f,0xa3,0xea, 0x0f,0x83,0xee,1,0,0, 0x48,0x8d,0x50,0x40,
  0x48,0x83,0x3c,0xc5,0,2,0x60,0,1, 0x0f,0x85,0xdb,1,0,0,
  0x48,0xc7,4,0xd5,0,0,0x60,0,0,0,0,0]⟩

def idleBytes : ByteArray := ⟨#[
  0xb8,1,0,0,0, 0x89,0xe9, 0xd3,0xe0, 0xf7,0xd0, 0x66,0x41,0x21,0xc5,
  0x0f,0x85,0x3c,0xfa,0xff,0xff, 0xbe,0x40,0,0,0, 0xbf,0x10,0,0,0,
  0x44,0x89,0x74,0x24,8, 0xe8,0x27,1,0,0, 0x8b,0x4c,0x24,8,
  0x48,0x85,0xc0, 0x0f,0x85,0x2a,0xf9,0xff,0xff]⟩

def windows (b : ByteArray) : Bool :=
  b.extract 0x1383 0x1388 == (⟨#[0xbc,0x20,0xb0,0x11,0]⟩ : ByteArray) &&
  b.extract 0x18265 0x1826c == (⟨#[0x48,0x81,0xec,0x88,0,0,0]⟩ : ByteArray) &&
  b.extract 0x18160 0x18165 == (⟨#[0xb8,0,0,0x60,0]⟩ : ByteArray) &&
  b.extract 0x18180 0x181ae == initBytes && b.extract 0x181c0 0x181dd == linkBytes &&
  b.extract 0x184a6 0x184c0 == maskBytes && b.extract 0x184c5 0x184d4 == intakeBytes &&
  b.extract 0x1851e 0x18550 == probeBytes && b.extract 0x18550 0x185ad == guardBytes &&
  b.extract 0x18af0 0x18b26 == idleBytes

/-- Operands of the pinned forms, including both independent computations
of the flag address and the return edge from the updated 16-bit mask. -/
def operands (b : ByteArray) : Prop :=
  le b 0x18161 4 = base ∧ le b 0x18195 4 = base + 4096 ∧
  le b 0x1819f 4 = addr CUR ∧ le b 0x181a3 4 = rec 15 ∧
  le b 0x181a8 4 = addr (rec 0 + 3) ∧ le b 0x184c7 4 = addr (rec 0 + 64) ∧
  le b 0x1855e 4 = addr CUR ∧ le b 0x18596 4 = base + 8*64 ∧
  le b 0x18591 1 = 64 ∧ le b 0x185a5 4 = base ∧ le b 0x185a9 4 = 0 ∧
  0x11eb05 + le b 0x18b01 4 - 2^32 = 0x11e541 ∧
  le b 0x1384 4 = 0x11b020 ∧ le b 0x18268 4 = 0x88

structure Linked (b : ByteArray) : Prop where
  image : ServiceResidentImage.check b
  code : windows b
  fields : operands b
  stack : callerSP b = 0x11af90
  args : ∀ s : Site, s.args b = (16,64)

private theorem site_windows : windows resident := by
  simp only [windows,Bool.and_eq_true,checked_slice]
  decide +kernel

private theorem site_operands : operands resident := by
  simp only [operands,residentView.le]
  decide +kernel

theorem stack_of_fields {b : ByteArray} (h : operands b) : callerSP b = 0x11af90 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,top,frame⟩ := h
  rw [callerSP,top,frame]

private theorem site_args (s : Site) : s.args resident = (16,64) := by
  cases s <;> simp only [Site.args,residentView.le] <;> decide +kernel

/-- No disassembler or external hash in the proof. All byte comparisons and
immediate fields are checked against the complete embedded ELF. -/
theorem linked : Linked resident :=
  ⟨resident_image,site_windows,site_operands,stack_of_fields site_operands,site_args⟩

theorem Linked.site {b : ByteArray} (h : Linked b) (s : Site) :
    target b s.pc = some 0x11ec40 ∧ s.args b = (16,64) ∧
    Backend.X64.Invoke.Decodes program (b.extract 0x18c40 0x18cef).data.toList := by
  obtain ⟨body,probe,idle,_⟩ := ServiceResidentImage.scheduler h.image
  exact ⟨by cases s <;> assumption, h.args s, body⟩

#print axioms linked

end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
