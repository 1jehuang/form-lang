import FormLang.Architecture.ServiceResidentIssueDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
/-- The operand expressions come from live registers and the decoded
operation. As with Packet, these are physical addresses in the fixed
supervisor projection. Only flags used by a branch are tracked. -/
def stack (x : XSt) (k : Nat) := (x.r RSP + k) % 2^64
def ptr (x : XSt) := (x.r 6 + x.r 7) % 2^64
def epochPtr (x : XSt) := (x.r 2 + 0x11b800) % 2^64
def fuelPtr (x : XSt) := (x.r 2 + 0x11b808) % 2^64

def put (x : XSt) (a v : Nat) := (touch x a).setM a (v % 2^64)
def get (x : XSt) (a r : Nat) := (touch x a).set r (x.m.mem a % 2^64)

def act (o : Op) (k : Nat) (s : S) : S :=
  let x := s.cpu
  let p := s.pc+k
  match o with
  | .saveNine => ⟨p,put x (stack x 8) (x.r 9)⟩
  | .zeroIndex => ⟨p,x.set 7 0⟩
  | .keepMode => ⟨p,x.set 9 (x.r 8 % 2^32)⟩
  | .keepTag => ⟨p,x.set 8 (x.r 6 % 2^32)⟩
  | .saveOwner => ⟨p,put x (stack x 16) (x.r 2)⟩
  | .point => ⟨p,x.set 6 (x.r 1)⟩
  | .reset => ⟨p,x.set 2 0⟩
  | .load => ⟨p,Packet.readByte x 0 (ptr x)⟩
  | .offset => ⟨p,x.set 1 (8*x.r 7 % 2^32)⟩
  | .advance => ⟨p,x.set 7 ((x.r 7+1)%2^64)⟩
  | .shift => ⟨p,x.set 0 ((x.r 0 <<< (x.r 1%64)) % 2^64)⟩
  | .mergeByte => ⟨p,x.set 2 ((x.r 2 ||| x.r 0) % 2^64)⟩
  | .compare => ⟨p,Gate.cmp x (x.r 7) 8⟩
  | .back d => ⟨if x.zf then p else p-d,x⟩
  | .ticket => ⟨p,x.set 0 (x.r 2)⟩
  | .restorePtr => ⟨p,x.set 1 (x.r 6)⟩
  | .restoreOwner => ⟨p,get x (stack x 16) 2⟩
  | .restoreTag => ⟨p,x.set 6 (x.r 8 % 2^32)⟩
  | .restoreMode => ⟨p,x.set 8 (x.r 9 % 2^32)⟩
  | .restoreNine => ⟨p,get x (stack x 8) 9⟩
  | .terminal => ⟨p,Gate.cmp x (x.r 0) (2^64-1)⟩
  | .je d => ⟨if x.zf then p+d else p,x⟩
  | .stride => ⟨p,x.set 2 (16*x.r 2 % 2^64)⟩
  | .epoch => ⟨p,Gate.cmp (touch x (epochPtr x)) (x.r 0) (x.m.mem (epochPtr x) % 2^64)⟩
  | .jne d => ⟨if x.zf then p else p+d,x⟩
  | .mode => ⟨p,Gate.cmp x (x.r 8 % 256) 0⟩
  | .fuel => ⟨p,get x (fuelPtr x) 6⟩
  | .length => ⟨p,Gate.cmp x (x.r 6) (x.r 11)⟩
  | .jb d => ⟨if x.cf then p+d else p,x⟩
  | .inc => ⟨p,x.set 0 ((x.r 0 + 1) % 2^64)⟩
  | .sub => ⟨p,x.set 6 ((x.r 6 + 2^64 - x.r 11) % 2^64)⟩
  | .putEpoch => ⟨p,put x (epochPtr x) (x.r 0)⟩
  | .putFuel => ⟨p,put x (fuelPtr x) (x.r 6)⟩
  | .clearStatus => ⟨p,x.set 6 0⟩
  | .clearMode => ⟨p,x.set 8 0⟩
  | .jump d => ⟨p-d,x⟩

/-- Proof obligations on the operand selected by the CPU. No owner or
ledger parameter occurs in the interpreter. -/
def Permit (i : Nat) (x : XSt) : Op → Prop
  | .saveNine | .restoreNine => stack x 8 = 0x11af98
  | .saveOwner | .restoreOwner => stack x 16 = 0x11afa0
  | .load => data i ≤ ptr x ∧ ptr x < data i+8
  | .epoch | .putEpoch => epochPtr x = 0x11b800 + 16*i
  | .fuel | .putFuel => fuelPtr x = 0x11b808 + 16*i
  | _ => True

def Inside (pc : Nat) := (0x11e63a ≤ pc ∧ pc < 0x11e6cb) ∨
  (0x11e805 ≤ pc ∧ pc < 0x11e80a) ∨ (0x11e9b8 ≤ pc ∧ pc < 0x11e9bf) ∨
  (0x11eb51 ≤ pc ∧ pc < 0x11eb64)

instance (pc : Nat) : Decidable (Inside pc) := by unfold Inside; infer_instance

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
