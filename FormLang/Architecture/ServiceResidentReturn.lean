import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentWipe
import FormLang.Architecture.ServicePilotLiveDecode

/-! Fixed-template control and GPR/memory effects only. Assume the checked bytes
at execution, coherent identity-mapped RAM and uninterrupted completion from
the indicated cut. Flags, translation/cache effects, UART delivery, reachability
of the cut, execution of C and hardware timing are outside the projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Return
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe (route wipe observe memory)
open Sys.KBootPages (le)

def code (b : ByteArray) : Bool :=
  b.extract 0x13d5 0x13da == (⟨#[0xe8,0x86,0xdd,1,0]⟩ : ByteArray) &&
  b.extract 0x18b90 0x18bac == (⟨#[0xa8,0x20,0x75,0x60,0x83,0xef,1,
    0x0f,0x84,0xb3,0xf8,0xff,0xff,0xba,0xfd,3,0,0,0xec,0xa8,0x1e,0x74,0xe9,
    0xe9,0xa4,0xf8,0xff,0xff]⟩ : ByteArray) &&
  b.extract 0x18bf4 0x18c19 == (⟨#[0x48,0x83,0xc6,1,0xba,0xf8,3,0,0,
    0x0f,0xb6,0x46,0xff,0xee,0x48,0x81,0xfe,8,0xb4,0x11,0,
    0x0f,0x85,0x75,0xff,0xff,0xff,0xb9,1,0,0,0,0xe9,0x37,0xf8,0xff,0xff]⟩ : ByteArray) &&
  b.extract 0x18450 0x1847b == (⟨#[0x48,0x8b,0x5c,0x24,0x58,0x48,0x8b,0x6c,0x24,0x60,
    0x89,0xc8,0x4c,0x8b,0x64,0x24,0x68,0x4c,0x8b,0x6c,0x24,0x70,
    0x4c,0x8b,0x74,0x24,0x78,0x4c,0x8b,0xbc,0x24,0x80,0,0,0,0x48,0x81,0xc4,0x88,0,0,0,0xc3]⟩ : ByteArray) &&
  b.extract 0x1848b 0x1848f == (⟨#[0x31,0xc9,0xeb,0xc1]⟩ : ByteArray)

theorem checked : code resident := by
  simp only [code, Bool.and_eq_true, checked_slice]
  decide +kernel

theorem linked : ServiceResidentImage.target resident 0x1003d5 = some 0x11e160 ∧
    0x1003d5 + 5 = 0x1003da ∧ 0x11b020 - 8 = (0x11b018 : Nat) ∧
    0x11eba7 + le resident 0x18ba6 1 - 256 = 0x11eb90 ∧
    0x11eb94 + le resident 0x18b93 1 = 0x11ebf4 ∧
    0x11ebac + le resident 0x18ba8 4 - 2^32 = 0x11e450 ∧
    0x11ec0f + le resident 0x18c0b 4 - 2^32 = 0x11eb84 ∧
    0x11ec19 + le resident 0x18c15 4 - 2^32 = 0x11e450 ∧
    0x11e48f + le resident 0x1848e 1 - 256 = 0x11e450 := by
  refine ⟨(ServiceResidentImage.call resident_image (by decide)).1, ?_⟩
  simp only [residentView.le]
  decide +kernel

/-- CALL's projected stack write, not preservation across the controller. -/
def callMem (x : XSt) := X86.upd x.m.mem (x.r RSP - 8) (0x1003d5 + 5)

theorem call {x : XSt} (sp : x.r RSP = 0x11b020) :
    code resident ∧ ServiceResidentImage.target resident 0x1003d5 = some 0x11e160 ∧
    callMem x 0x11b018 = 0x1003da ∧ ∀ a, a ≠ 0x11b018 → callMem x a = x.m.mem a := by
  refine ⟨checked, linked.1, ?_, ?_⟩
  · rw [callMem, sp]; rfl
  · intro a h; simp [callMem, sp, X86.upd, h]

theorem wipeCode : ServiceResidentWipe.check resident := by
  simp only [ServiceResidentWipe.check, Bool.and_eq_true, checked_slice]
  decide +kernel

/-- At 11e450. Six qword reloads and MOV EAX,ECX. The stack is read
before ADD RSP,88h and the near RET reads the next qword. -/
def restore (x : XSt) : XSt :=
  let slot := fun d => x.m.mem (x.r RSP + d)
  let y := (x.set 3 (slot 0x58)).set 5 (slot 0x60)
  let y := y.set 0 (UInt32.ofNat (x.r 1)).toNat
  let y := (y.set 12 (slot 0x68)).set 13 (slot 0x70)
  (y.set 14 (slot 0x78)).set 15 (slot 0x80)

def popped (x : XSt) := x.m.mem (x.r RSP + 0x88)
def afterRet (x : XSt) := (restore x).set RSP (x.r RSP + 0x88 + 8)

structure Post (x y : XSt) (clean : Bool) : Prop where
  sites : code resident
  pc : popped y = 0x1003da
  sp : (afterRet y).r RSP = 0x11b020
  reloads : let r := (afterRet y).r
            r 3 = x.m.mem 0x11afe8 ∧ r 5 = x.m.mem 0x11aff0 ∧
            r 12 = x.m.mem 0x11aff8 ∧ r 13 = x.m.mem 0x11b000 ∧
            r 14 = x.m.mem 0x11b008 ∧ r 15 = x.m.mem 0x11b010
  mem : (afterRet y).m.mem = x.m.mem
  same : bytes (afterRet y) = bytes x
  eax : (afterRet y).r 0 = if clean then 1 else 0
  branch : route resident (UInt32.ofNat ((afterRet y).r 0)) = clean
  terminal : ServiceResidentWipe.Post resident clean (bytes x)
  success : observe resident (route resident (UInt32.ofNat ((afterRet y).r 0)))
    (memory (wipe resident (bytes (afterRet y)))) = some 0x10 ↔ clean = true

theorem common {x y : XSt} {clean : Bool} (sp : x.r RSP = 0x11af90)
    (ra : x.m.mem 0x11b018 = 0x1003da) (stack : y.r RSP = x.r RSP)
    (mem : y.m.mem = x.m.mem) (ecx : UInt32.ofNat (y.r 1) = if clean then 1 else 0) :
    Post x y clean := by
  have eax : (afterRet y).r 0 = if clean then 1 else 0 := by
    simp [afterRet, restore, RSP, ecx]; cases clean <;> rfl
  refine ⟨checked, ?_, ?_, ?_, mem, ?_, eax, ?_, ServiceResidentWipe.terminal wipeCode _ _, ?_⟩
  · rw [popped, stack, sp, mem]; exact ra
  · rw [afterRet, set_r, ite_eq_left rfl, stack, sp]
  · simp [afterRet, restore, RSP, show y.r 4 = 0x11af90 from stack.trans sp, mem]
  · funext a; change UInt8.ofNat (Isa.getB (y.m.mem (cell a)) (a % 8) 1) = _
    rw [mem]; rfl
  · rw [eax, route, ServiceResidentWipe.decoded wipeCode]; cases clean <;> rfl
  · rw [ServiceResidentWipe.controller wipeCode, eax]; cases clean <;> decide

theorem Post.entry {x y : XSt} {clean : Bool} (h : Post x y clean) :
    let r := resident.extract 0x13da 0x13e8
    (if route resident (UInt32.ofNat ((afterRet y).r 0)) then popped y + 14 + le r 10 4
     else popped y + 9 + le r 5 4) = if clean then 0x100633 else 0x100629 := by
  rw [h.branch, h.pc]
  rw [(ServiceResidentWipe.checked wipeCode).1]
  cases clean <;> decide +kernel

/-- Cut at 11eba3 immediately after IN AL,DX in the DONE sequence loop.
The success case needs no incoming ECX or payload-value premise. -/
def Ready (x : XSt) : Prop :=
  x.r 0 &&& 0x1e = 0 ∧ x.r 0 &&& 0x20 ≠ 0 ∧ x.r 6 = 0x11b407

def sent (x : XSt) : XSt :=
  let y := (x.set 6 (x.r 6 + 1)).set 2 0x3f8
  y.set 0 (bytes y (y.r 6 - 1)).toNat

/-- None leaves these two paths (retry, timeout processing or another byte).
A projected OUT records the operands, not a device acknowledgement. -/
def tail (x : XSt) : Option (Option (Nat × Nat) × XSt) :=
  if x.r 0 &&& 0x1e ≠ 0 then some (none, x)
  else if x.r 0 &&& 0x20 = 0 then none
  else let y := sent x
       if y.r 6 = 0x11b408 then some (some (y.r 2, y.r 0), y.set 1 1) else none

theorem done {x : XSt} (sp : x.r RSP = 0x11af90) (ra : x.m.mem 0x11b018 = 0x1003da)
    (h : Ready x) :
    tail x = some (some (0x3f8, (bytes x 0x11b407).toNat), (sent x).set 1 1) ∧
    Post x ((sent x).set 1 1) true := by
  obtain ⟨ok, ready, last⟩ := h
  constructor
  · have ptr : (sent x).r 6 = 0x11b408 := by simp [sent, last]
    have data : (sent x).r 0 = (bytes x 0x11b407).toNat := by
      simp [sent, last, bytes, Scrub.Low.byte]
    simp [tail, ok, ready, ptr, data, show (sent x).r 2 = 0x3f8 by simp [sent]]
  · apply common sp ra <;> simp [sent, RSP]

/-- The error jump does not clear ECX. A failing status alone is insufficient. -/
theorem error {x : XSt} (sp : x.r RSP = 0x11af90) (ra : x.m.mem 0x11b018 = 0x1003da)
    (bad : x.r 0 &&& 0x1e ≠ 0) (zero : UInt32.ofNat (x.r 1) = 0) :
    tail x = some (none, x) ∧ Post x x false := by
  exact ⟨by simp [tail, bad], common sp ra rfl rfl zero⟩

/-- Alternate unconditional failure cut at 11e48b: XOR ECX,ECX; JMP 11e450. -/
theorem failed {x : XSt} (sp : x.r RSP = 0x11af90) (ra : x.m.mem 0x11b018 = 0x1003da) :
    Post x (x.set 1 0) false := by
  apply common sp ra <;> simp [RSP]

#print axioms done
#print axioms error
#print axioms failed
end FormLang.Architecture.ServiceResidentWitnessElf.Return
