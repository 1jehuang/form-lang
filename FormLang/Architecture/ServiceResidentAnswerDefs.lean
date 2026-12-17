import FormLang.Architecture.ServiceResidentReclaim

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- Operands of the answer guard and the slot-clear loop. The three
blocks are disjoint. No marker or serial instruction is included. -/
def commonBytes : ByteArray := ⟨#[0x48,0x69,0xc5,0x0f,0x01,0x00,0x00,0xc6,
  0x80,0x00,0xc1,0x11,0x00,0x00,0x48,0x8d,
  0x90,0x0f,0xc2,0x11,0x00,0x48,0x05,0x01,
  0xc1,0x11,0x00,0x66,0x66,0x2e,0x0f,0x1f,
  0x84,0x00,0x00,0x00,0x00,0x00,0xc6,0x00,
  0x00,0x48,0x83,0xc0,0x02,0xc6,0x40,0xff,
  0x00,0x48,0x39,0xd0,0x75,0xf0,0x48,0x83,
  0x05,0xb8,0xcb,0xff,0xff,0x01]⟩

def checkBytes : ByteArray := ⟨#[0x48,0x85,0xc0,0x75,0x58,0x48,0x85,0xd2,
  0x0f,0x85,0x6d,0xfd,0xff,0xff,0xbe,0x02,
  0x00,0x00,0x00,0xe9,0xf1,0xfd,0xff,0xff]⟩

def valueBytes : ByteArray := ⟨#[0x48,0x83,0xe8,0x01,0x0f,0x85,0x14,0xfd,
  0xff,0xff,0x48,0x81,0xfa,0xff,0x00,0x00,
  0x00,0x0f,0x87,0x07,0xfd,0xff,0xff,0x41,
  0x89,0xd0,0xbe,0x03,0x00,0x00,0x00,0xe9,
  0x88,0xfd,0xff,0xff]⟩

structure Text (m : Prime.Mem) : Prop where
  common : ServiceLoader.block (Prime.image m) 0x11e80a 62 = commonBytes.data.toList
  check : ServiceLoader.block (Prime.image m) 0x11ea01 24 = checkBytes.data.toList
  value : ServiceLoader.block (Prime.image m) 0x11ea5e 36 = valueBytes.data.toList

inductive Op where
  | scale | tag | limit | cursor | nop | left | add | right | cmp | again | serial
  | ax | result | dx | badDX | invalid | joinInvalid
  | dec | badAX | bound | large | copy | ok | joinResult
  deriving DecidableEq, Repr

def exit (p : Nat) : Prop := p = 0x11e77c ∨ p = 0x11e848

def entry (r : Response) (x : XSt) : S :=
  match r with
  | .rejected | .cancelled => ⟨0x11e80a,x⟩
  | .invalid | .result _ => ⟨0x11ea01,x⟩

def delay : Response → Nat
  | .rejected | .cancelled => 0
  | .invalid => 6
  | .result _ => 9

def encoded (x : XSt) (r : Response) : Prop :=
  x.r 6 = (Sys.KServiceABI.encode r).1.toNat ∧ x.r 8 = (Sys.KServiceABI.encode r).2.toNat

/-- Only paid service passes through the canonical pair check. -/
def pair (x : XSt) : Response → Prop
  | .invalid => x.r 0 = 0 ∧ x.r 2 = 0 ∧ x.r 8 = 0
  | .result v => x.r 0 = 1 ∧ x.r 2 = v.toNat
  | r => encoded x r

structure Ready (x : XSt) (e : Entry) : Prop where
  code : Code x.m.mem
  owner : x.r 5 = e.frame.owner
  small : e.frame.owner < 16
  reply : pair x e.response

/-- Local tick of the byte store, starting at the first IMUL. The tag is
separate from the 135 iterations that each write two more bytes. -/
def whenZero (d : Nat) : Nat :=
  if d = 0 then 2 else 6 + 5*((d-1)/2) + 2*((d-1)%2)

#print axioms Ready
#print axioms whenZero

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
