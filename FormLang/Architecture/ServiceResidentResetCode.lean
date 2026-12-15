import FormLang.Architecture.ServiceResidentWitnessImage

/-! Post-guest supervisor staging reset, distinct from both end_service's
private-page reset and the terminal controller wipe. Pin the entire wrapper,
including the padding skipped by the short jump. Only these fixed MOV,
CALL, CMP, ADD and branch forms are projected. `ServiceResidentImage.check`
alone checks the CALL targets and reset object, not this whole caller. -/
namespace FormLang.Architecture.ServiceResidentReset
open Backend.X64 Backend.X64.Scrub
open Sys.KBootPages (le)
open ServiceResidentImage (target calls)
open ServiceResidentWitnessElf (resident checked_slice resident_image)

/-- 0x11e713: reload the shifted pointer, pass 256 (not the guest length),
spill the pair, CALL, then reload R8B, R9 and the pair and jump to CMP. -/
def wrapper : ByteArray := ⟨#[
  0x48,0x8b,0x7c,0x24,0x18, 0xbe,0,1,0,0,
  0x48,0x89,0x44,0x24,0x10, 0x48,0x89,0x54,0x24,8,
  0xe8,0x94,0x1f,0xfe,0xff,
  0x44,0x0f,0xb6,0x44,0x24,0x27, 0x4c,0x8b,0x4c,0x24,0x28,
  0x48,0x8b,0x44,0x24,0x10, 0x48,0x8b,0x54,0x24,8, 0xeb,0x2e,
  0x0f,0x1f,0x80,0,0,0,0, 0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0,
  0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]⟩

/-- 0x11e760: increment and test for completion. At 0x11e771 the SIB
selects 8*R9 with no base register. Nonzero falls through to MOV/JMP. -/
def loopBytes : ByteArray := ⟨#[
  0x49,0x83,0xc1,1, 0x49,0x81,0xf9,0,1,0,0, 0x0f,0x84,0x90,2,0,0,
  0x4a,0x83,0x3c,0xcd,0,0xb9,0x11,0,0, 0x74,0xe4,
  0x44,0x89,0xf1, 0xe9,0xcc,0xfc,0xff,0xff]⟩

def check (b : ByteArray) := ServiceResidentImage.check b &&
  b.extract 0x18713 0x18760 == wrapper && b.extract 0x18760 0x18784 == loopBytes

variable {b : ByteArray}

theorem image (ok : check b) : ServiceResidentImage.check b :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem resident_check : check resident := by
  simp only [check,resident_image,Bool.and_eq_true,checked_slice]
  decide +kernel

/-- Decode the operands of the pinned forms. Displacements at 0x11e727,
0x11e77a and 0x11e77f are negative. The two branches to 0x11e771 arrive
from different instructions: the initial JMP and the untaken exit JE. -/
structure Operands where
  pointer : Nat
  count : Nat
  saveAX : Nat
  saveDX : Nat
  callee : Nat
  loadByte : Nat
  loadIndex : Nat
  loadAX : Nat
  loadDX : Nat
  firstPC : Nat
  increment : Nat
  limit : Nat
  donePC : Nat
  scale : Nat
  base : Nat
  expected : Nat
  zeroPC : Nat
  failPC : Nat
  deriving DecidableEq

def decode (b : ByteArray) : Operands :=
  let c := b.extract 0x18713 0x18760
  let l := b.extract 0x18760 0x18784
  ⟨le c 4 1, le c 6 4, le c 14 1, le c 19 1, 0x11e72c + le c 21 4 - 2^32,
   le c 30 1, le c 35 1, le c 40 1, le c 45 1, 0x11e743 + le c 47 1,
   le l 3 1, le l 7 4, 0x11e771 + le l 13 4,
   2^(le l 20 1 / 64), le l 21 4, le l 25 1, 0x11e77c + le l 27 1 - 256,
   0x11e784 + le l 32 4 - 2^32⟩

def site : Operands :=
  ⟨24,256,16,8,0x1006c0,39,40,16,8,0x11e771,1,256,0x11ea01,8,0x11b900,0,0x11e760,0x11e450⟩

theorem decoded (ok : check b) : decode b = site := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [decode,ok.1.2,ok.2]
  decide +kernel

/-- Layout and object evidence for the same file as the caller, including
both CALLs. Backend instruction offsets start at zero at 0x1006c0. -/
structure Linked (b : ByteArray) : Prop where
  guest : target b 0x11e70e = some 0x10040f
  call : target b 0x11e727 = some 0x1006c0
  caller : ServiceResidentPages.field b 2 12 + (0x18713-0x18000) = 0x11e713
  fits : 0x18784 ≤ 0x18000 + ServiceResidentPages.field b 2 16
  operands : decode b = site
  object : encodeAll reset = .ok (b.extract 0x16c0 0x1724)
  ret : bpos reset 28 = 99 ∧ fetchX reset 28 = some .ret

theorem linked (ok : check b) : Linked b := by
  have h := image ok
  obtain ⟨_,layout,_,guest,_⟩ := ServiceResidentImage.parts h
  simp only [ServiceResidentImage.layout,decide_eq_true_eq] at layout
  exact ⟨(ServiceResidentImage.call h (by simp [calls])).1,
    (ServiceResidentImage.call h (by simp [calls])).1,by omega,by omega,
    decoded ok,(ServicePilotReset.linked guest.reset).2,reset_branches.2.2.2.2,rfl⟩

/-- Every reset instruction, including the signed branch displacements and
terminal RET, decodes at its own byte position within the checked slice. -/
theorem instruction (ok : check b) (k : Nat) (hk : k < reset.length) :
    dec ((bytesOf (b.extract 0x16c0 0x1724).data.toList).drop (bpos reset k)) =
      some (withRel (relAt reset k reset[k]) reset[k], blen reset[k]) ∧
    brOk reset k reset[k] = true := by
  have eq := (linked ok).object
  rw [reset_encodeAll] at eq
  rw [← Except.ok.inj eq]
  simpa only [List.toList_toArray] using reset_decoded.2.2.2 k hk

#print axioms resident_check
#print axioms instruction

end FormLang.Architecture.ServiceResidentReset
