import FormLang.Architecture.ServiceResidentTransmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Inline nonce, two non-idle calls to read_bytes, the three compares,
and R13W selection. Branches are relative to the next instruction. -/
inductive Op where
  | down | save12 | end | testLength | saveBP | mode | dest | status
  | input | error | ready | limit | idle | nop | dec | restoreBP
  | fail | restore12 | up | ret | bumpBP | data | clear | storeBP
  | cmpBP | one | destN | endN | bumpDI | storeDI | cmpDI | zero
  | eight | testAX | destO | size | compareOwner | owner | shift | invert
  | remove
  | fetchWord (displacement : Nat)
  | compare (offset : Nat)
  | jmp (back : Bool) (delta : Nat)
  | je (back : Bool) (delta : Nat)
  | jne (back : Bool) (delta : Nat)
  | call (back : Bool) (delta : Nat)
  deriving DecidableEq, Repr

def exit (p : Nat) : Prop := p = 0x11e77c ∨ p = 0x11e541 ∨ p = 0x11eb05
instance (p : Nat) : Decidable (exit p) := by unfold exit; infer_instance

def Site (p : Nat) : Prop :=
  (0x11e0c0 ≤ p ∧ p < 0x11e11c) ∨ (0x11e138 ≤ p ∧ p < 0x11e158) ∨
  (0x11ea31 ≤ p ∧ p < 0x11ea5e) ∨ (0x11ea82 ≤ p ∧ p < 0x11eb05)
instance (p : Nat) : Decidable (Site p) := by unfold Site; infer_instance

/-- The only six writable aligned words: return address, two saved
registers, and the cells containing the three received fields. -/
def Scratch (a : Nat) : Prop :=
  a = 0x11af88 ∨ a = 0x11af70 ∨ a = 0x11af78 ∨
  a = 0x11afd0 ∨ a = 0x11afd8 ∨ a = 0x11afc8

/-- Respect the preceding projection's data-cache touches as well as the
contents of neighboring bytes in each covering word. -/
def put (x : XSt) (p : Nat) (v : UInt8) := ServiceResidentPacked.store (touch x p) p v

def fill (x : XSt) (p : Nat) : List UInt8 → XSt
  | [] => x
  | v::vs => fill (put x p v) (p+1) vs

#print axioms fill
#print axioms Scratch

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
