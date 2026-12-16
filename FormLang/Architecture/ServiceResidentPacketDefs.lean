import FormLang.Architecture.ServiceResidentGateTrace

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- The remaining controller code window on the current word image. Only
loaded bytes, not BSS or padding, are covered. -/
def Code (m : Prime.Mem) : Prop := ∀ (a n : Nat), 0x11e000 ≤ a → a+n ≤ 0x11ecef →
  ServiceLoader.block (Prime.image m) a n =
    (resident.extract (a-0x106000) (a-0x106000+n)).data.toList

/-- The first 141 bytes after the hit. The sequence operand uses RIP-relative
addressing. The two length checks use independent width and stride operands. -/
def bytes : ByteArray := ⟨#[
  0x48,0x83,0x3d,0x4b,0xce,0xff,0xff,0xff,
  0x0f,0x84,0xc1,0x01,0x00,0x00,
  0x89,0xea,
  0x48,0x69,0xca,0x0f,0x01,0x00,0x00,
  0x0f,0xb6,0xb1,0x00,0xc1,0x11,0x00,
  0x40,0x80,0xfe,0x01,
  0x0f,0x85,0x30,0x02,0x00,0x00,
  0x0f,0xb6,0x81,0x02,0xc1,0x11,0x00,
  0x0f,0xb6,0x89,0x01,0xc1,0x11,0x00,
  0xc1,0xe0,0x08,
  0x01,0xc8,
  0x89,0xc0,
  0x48,0x83,0xe8,0x0c,
  0x48,0x3d,0x00,0x01,0x00,0x00,
  0x0f,0x87,0x0b,0x02,0x00,0x00,
  0x4c,0x69,0xc5,0x0f,0x01,0x00,0x00,
  0x41,0x0f,0xb6,0xb8,0x0e,0xc1,0x11,0x00,
  0x49,0x8d,0x88,0x03,0xc1,0x11,0x00,
  0x45,0x0f,0xb6,0x80,0x0d,0xc1,0x11,0x00,
  0xc1,0xe7,0x08,
  0x46,0x8d,0x1c,0x07,
  0x4d,0x89,0xda,
  0x4c,0x39,0xd8,
  0x0f,0x85,0xda,0x01,0x00,0x00,
  0x44,0x0f,0xb6,0x41,0x08,
  0x41,0x80,0xf8,0x01,
  0x0f,0x87,0xcb,0x01,0x00,0x00]⟩

structure Text (m : Prime.Mem) : Prop where
  body : ServiceLoader.block (Prime.image m) 0x11e5ad 141 = bytes.data.toList

theorem Code.text {m} (c : Code m) : Text m := by
  have link : (resident.extract 0x185ad 0x1863a == bytes) = true := by
    rw [checked_slice]; decide +kernel
  refine ⟨(c _ _ (by decide) (by decide)).trans ?_⟩
  exact congrArg (fun b : ByteArray => b.data.toList) (eq_of_beq link)

inductive Op where
  | serial | je (delta : Nat) | owner | scale | tag | test | jne (delta : Nat)
  | high | low | shift | add | narrow | sub | cap | ja (delta : Nat)
  | stride | sizeHi | pointer | sizeLo | upper | sum | save | length | readMode | mode
  deriving DecidableEq, Repr

def entry (x : XSt) : S := ⟨0x11e5ad,x⟩
def exit (pc : Nat) := pc = 0x11e77c ∨ pc = 0x11e805 ∨ pc = 0x11e63a

def tag (x : XSt) (i : Nat) := byte x (start i)
def count (x : XSt) (i : Nat) := outer slotLayout x i
def size (x : XSt) (i : Nat) := inner slotLayout x i
def data (i : Nat) := 0x11c103 + 271*i
def mode (x : XSt) (i : Nat) := byte x (data i + 8)

def sized (n : Nat) := 12 ≤ n ∧ n ≤ 268
instance (n : Nat) : Decidable (sized n) := by unfold sized; infer_instance

def valid (x : XSt) (i : Nat) : Prop :=
  tag x i = 1 ∧ sized (count x i) ∧ size x i = count x i - 12 ∧ mode x i ≤ 1
instance (x : XSt) (i : Nat) : Decidable (valid x i) := by unfold valid; infer_instance

def delta (n : Nat) := (n + 2^64 - 12) % 2^64

#print axioms Code.text
#print axioms valid

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
