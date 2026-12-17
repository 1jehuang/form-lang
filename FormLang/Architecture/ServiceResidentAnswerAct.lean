import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- As for Issue, data accesses here are successful physical-word accesses
and only the flags consumed by branches are tracked. Displacements are
relative to the next byte PC. No response or owner oracle is consulted. -/
def zeroAt (x : XSt) (a : Nat) := store (touch x a) a 0

def bump (x : XSt) (a : Nat) := (touch x a).setM a ((x.m.mem a + 1) % 2^64)

def act (op : Op) (k : Nat) (s : S) : S :=
  let x := s.cpu
  let p := s.pc+k
  match op with
  | .scale => ⟨p,x.set 0 (271*x.r 5 % 2^64)⟩
  | .tag => ⟨p,zeroAt x ((x.r 0+0x11c100) % 2^64)⟩
  | .limit => ⟨p,x.set 2 ((x.r 0+0x11c20f) % 2^64)⟩
  | .cursor => ⟨p,x.set 0 ((x.r 0+0x11c101) % 2^64)⟩
  | .nop => ⟨p,x⟩
  | .left => ⟨p,zeroAt x (x.r 0)⟩
  | .add => ⟨p,x.set 0 ((x.r 0+2) % 2^64)⟩
  | .right => ⟨p,zeroAt x ((x.r 0+2^64-1) % 2^64)⟩
  | .cmp => ⟨p,Gate.cmp x (x.r 0) (x.r 2)⟩
  | .again => ⟨if x.zf then p else p-16,x⟩
  | .serial => ⟨p,bump x (p-0x3448)⟩
  | .ax => ⟨p,Gate.cmp x (x.r 0) 0⟩
  | .result => ⟨if x.zf then p else p+0x58,x⟩
  | .dx => ⟨p,Gate.cmp x (x.r 2) 0⟩
  | .badDX => ⟨if x.zf then p else p-0x293,x⟩
  | .invalid => ⟨p,x.set 6 2⟩
  | .joinInvalid => ⟨p-0x20f,x⟩
  | .dec => ⟨p,Gate.cmp (x.set 0 ((x.r 0+2^64-1) % 2^64)) (x.r 0) 1⟩
  | .badAX => ⟨if x.zf then p else p-0x2ec,x⟩
  | .bound => ⟨p,Gate.cmp x (x.r 2) 255⟩
  | .large => ⟨if x.cf || x.zf then p else p-0x2f9,x⟩
  | .copy => ⟨p,x.set 8 (x.r 2 % 2^32)⟩
  | .ok => ⟨p,x.set 6 3⟩
  | .joinResult => ⟨p-0x278,x⟩

/-- The dynamic store countdown and RIP-relative address are obligations
of the proof, not runtime guard rails. -/
def Permit (i p : Nat) (x : XSt) : Op → Prop
  | .tag => (x.r 0+0x11c100) % 2^64 = base i
  | .left => base i < x.r 0 ∧ x.r 0 < base i + 270
  | .right => base i + 2 ≤ x.r 0 - 1 ∧ x.r 0 ≤ base i + 271 ∧ x.r 0 < 2^64
  | .serial => p-0x3448 = 0x11b400
  | _ => True

def Inside (p : Nat) := (0x11e80a ≤ p ∧ p < 0x11e848) ∨
  (0x11ea01 ≤ p ∧ p < 0x11ea19) ∨ (0x11ea5e ≤ p ∧ p < 0x11ea82)
instance (p : Nat) : Decidable (Inside p) := by unfold Inside; infer_instance

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
