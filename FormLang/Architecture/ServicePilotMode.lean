import FormLang.Architecture.ServicePilotRestore

/-! Project the 32-bit startup writes and the first 64-bit setup block.
Assume flat protected-mode entry, paging off, supported control writes,
identity mapping and successful descriptor loads. These are requested
values, not a model of CPU validation, hidden state or TLB effects. -/
namespace FormLang.Architecture.ServicePilotMode
open Sys.KBootPages (le jobCR3)

def prefixBytes : ByteArray := ⟨#[
  0xfa,0xfc,0x0f,1,0x15,0xa8,0x10,0x10,0,0xb8,0x20,0,0,0,0x0f,0x22,
  0xe0,0xb8,0,0x30,0x10,0,0x0f,0x22,0xd8,0xb9,0x80,0,0,0xc0,0x0f,0x32,
  0x0d,0,9,0,0,0x0f,0x30,0x0f,0x20,0xc0,0x0d,8,0,1,0x80,0x0f,
  0x22,0xc0,0xea,0x49,0,0x10,0,8,0,0x66,0xb8,16,0,0x8e,0xd8,0x8e,
  0xc0,0x8e,0xd0,0xbc,0x50,0xcf,0x10,0]⟩

def gdtBytes : ByteArray := ⟨#[
  0xff,0xff,0,0,0,0x9a,0xaf,0,0xff,0xff,0,0,0,0x92,0xcf,0,
  0xff,0xff,0,0,0,0xf2,0xcf,0,0xff,0xff,0,0,0,0xfa,0xaf,0]⟩

def startup (b : ByteArray) := b.extract 0x1010 0x1058
def segments (b : ByteArray) := b.extract 0x2078 0x2098
def gdtr (b : ByteArray) := b.extract 0x20a8 0x20ae

def check (b : ByteArray) := startup b == prefixBytes && segments b == gdtBytes &&
  gdtr b == (⟨#[0x37,0,0x70,0x10,0x10,0]⟩ : ByteArray)

/-- The setup overwrites CR4 rather than preserving unrequested features.
The initial CR3 matches the word later used to resume tenant A. -/
theorem controls {b : ByteArray} (ok : check b) (pages : Sys.KBootPages.accept b) :
    let c := startup b
    le c 10 4 = 0x20 ∧ le c 18 4 = jobCR3 b .a ∧ le c 18 4 = 0x103000 ∧
    le c 26 4 = 0xc0000080 ∧ le c 33 4 = 0x900 ∧ le c 43 4 = 0x80010008 := by
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ok.1.1,pages.2 .a (by simp)]
  decide +kernel

/-- Requested PG, WP, TS, LME and NXE are set independently of entry
values. Every bit outside the OR masks retains its input value. -/
theorem flags {b : ByteArray} (ok : check b) (cr0 efer : Nat) :
    let cr := cr0 ||| le (startup b) 43 4
    let ms := efer ||| le (startup b) 33 4
    cr.testBit 31 ∧ cr.testBit 16 ∧ cr.testBit 3 ∧ ms.testBit 8 ∧ ms.testBit 11 ∧
    (∀ i, (0x80010008 : Nat).testBit i = false → cr.testBit i = cr0.testBit i) ∧
    (∀ i, (0x900 : Nat).testBit i = false → ms.testBit i = efer.testBit i) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  have a : le (startup b) 43 4 = 0x80010008 := by rw [ok.1.1]; decide +kernel
  have m : le (startup b) 33 4 = 0x900 := by rw [ok.1.1]; decide +kernel
  simp only [a,m,Nat.testBit_or]
  refine ⟨?_,?_,?_,?_,?_,fun i h => by rw [h,Bool.or_false],fun i h => by rw [h,Bool.or_false]⟩
  all_goals exact Bool.or_eq_true_iff.mpr (.inr (by decide +kernel))

/-- Far jump lands immediately after its selector. GDT covers the 16-byte
TSS descriptor as well as the four code/data selectors. -/
theorem landing {b : ByteArray} (ok : check b) :
    let c := startup b
    let g := gdtr b
    le c 5 4 = 0x1010a8 ∧ le g 2 4 = 0x101070 ∧ le g 0 2 = 55 ∧
    le c 51 4 = 0x100010 + 57 ∧ le c 55 2 = 8 ∧ le c 59 2 = 16 ∧
    le g 2 4 + le c 55 2 = 0x101078 ∧ le g 2 4 + le c 59 2 = 0x101080 ∧
    le (segments b) 0 8 = 0xaf9a000000ffff ∧ le (segments b) 8 8 = 0xcf92000000ffff ∧
    le (segments b) 16 8 = 0xcff2000000ffff ∧ le (segments b) 24 8 = 0xaffa000000ffff ∧
    le c 68 4 = BootInterrupt.frame false := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ok.1.1,ok.1.2,ok.2]
  decide +kernel

def entryCheck (b : ByteArray) :=
  b.extract 24 28 == (⟨#[16,0,16,0]⟩ : ByteArray) &&
  b.extract 0x1000 0x100c == (⟨#[2,0xb0,0xad,0x1b,0,0,0,0,0xfe,0x4f,0x52,0xe4]⟩ : ByteArray)

/-- ELF32 entry with the first PT_LOAD placement checked separately. -/
theorem entry {b : ByteArray} (ok : entryCheck b) (mode : check b) :
    let m := b.extract 0x1000 0x100c
    let pc := le (b.extract 24 28) 0 4
    le m 0 4 = 0x1badb002 ∧ le m 4 4 = 0 ∧
    (le m 0 4 + le m 4 4 + le m 8 4) % 2^32 = 0 ∧
    pc = 0x100010 ∧ pc + 57 = le (startup b) 51 4 ∧ pc + (startup b).size = 0x100058 := by
  simp only [entryCheck,check,Bool.and_eq_true,beq_iff_eq] at ok mode
  simp only [ok.1,ok.2,mode.1.1]
  decide +kernel

end FormLang.Architecture.ServicePilotMode
