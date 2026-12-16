import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- The fixed supervisor memory projection. As in the packed row reader,
addresses are physical. Record data touches, not a translation or fetch
microarchitecture. Only flags consumed by a branch are modelled. -/
def atReg (x : XSt) (r off : Nat) := (x.r r + off) % 2^64

def seqAddr (next : Nat) := (next + 2^64 - 0x31b5) % 2^64

def readByte (x : XSt) (r a : Nat) := (touch x a).set r (byte x a)

def act (op : Op) (k : Nat) (s : S) : S :=
  let x := s.cpu
  let p := s.pc+k
  match op with
  | .serial =>
    let a := seqAddr p
    ⟨p,Gate.cmp (touch x a) (x.m.mem a % 2^64) (2^64-1)⟩
  | .je d => ⟨if x.zf then p+d else p,x⟩
  | .owner => ⟨p,x.set 2 (x.r 5 % 2^32)⟩
  | .scale => ⟨p,x.set 1 (271*x.r 2 % 2^64)⟩
  | .tag => ⟨p,readByte x 6 (atReg x 1 0x11c100)⟩
  | .test => ⟨p,Gate.cmp x (x.r 6 % 256) 1⟩
  | .jne d => ⟨if x.zf then p else p+d,x⟩
  | .high => ⟨p,readByte x 0 (atReg x 1 0x11c102)⟩
  | .low => ⟨p,readByte x 1 (atReg x 1 0x11c101)⟩
  | .shift => ⟨p,x.set 0 (256*x.r 0 % 2^32)⟩
  | .add => ⟨p,x.set 0 ((x.r 0 + x.r 1) % 2^32)⟩
  | .narrow => ⟨p,x.set 0 (x.r 0 % 2^32)⟩
  | .sub => ⟨p,x.set 0 (delta (x.r 0))⟩
  | .cap => ⟨p,Gate.cmp x (x.r 0) 256⟩
  | .ja d => ⟨if x.cf || x.zf then p else p+d,x⟩
  | .stride => ⟨p,x.set 8 (271*x.r 5 % 2^64)⟩
  | .sizeHi => ⟨p,readByte x 7 (atReg x 8 0x11c10e)⟩
  | .pointer => ⟨p,x.set 1 (atReg x 8 0x11c103)⟩
  | .sizeLo => ⟨p,readByte x 8 (atReg x 8 0x11c10d)⟩
  | .upper => ⟨p,x.set 7 (256*x.r 7 % 2^32)⟩
  | .sum => ⟨p,x.set 11 ((x.r 7+x.r 8) % 2^32)⟩
  | .save => ⟨p,x.set 10 (x.r 11)⟩
  | .length => ⟨p,Gate.cmp x (x.r 0) (x.r 11)⟩
  | .readMode => ⟨p,readByte x 8 (atReg x 1 8)⟩
  | .mode => ⟨p,Gate.cmp x (x.r 8 % 256) 1⟩

/-- Not consulted by the interpreter. Require the exact selected address,
not just membership in the packed table. -/
def Permit (i : Nat) (s : S) (op : Op) (k : Nat) : Prop := match op with
  | .serial => seqAddr (s.pc+k) = 0x11b400
  | .tag => atReg s.cpu 1 0x11c100 = start i
  | .high => atReg s.cpu 1 0x11c102 = start i + 2
  | .low => atReg s.cpu 1 0x11c101 = start i + 1
  | .sizeHi => atReg s.cpu 8 0x11c10e = start i + 14
  | .sizeLo => atReg s.cpu 8 0x11c10d = start i + 13
  | .readMode => atReg s.cpu 1 8 = start i + 11
  | _ => True

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
