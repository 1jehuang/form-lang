import FormLang.Architecture.ServiceResidentRingTable
import FormLang.Architecture.ServiceLoader

/-! Resident controller entry through the first greeting setup. Only the
GPRs touched in this window, ZF (used by both back edges), and aligned
qword memory participate. Access permissions and uninterrupted execution
are assumptions of this instruction model. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64
open BootByteWalk (Bytes)

abbrev Mem := Nat → Nat

def image (m : Mem) : Bytes := fun a => ((m (a-a%8) / 256^(a%8)) % 256).toUInt8

def callBytes : List UInt8 := [0xe8,0x86,0xdd,1,0]

def entryBytes : List UInt8 :=
  [0xb8,0,0,0x60,0, 0x0f,0x1f,0x44,0,0,
   0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0, 0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] ++
  Scheduler.initBytes.data.toList ++
  [0x0f,0x1f,0x80,0,0,0,0, 0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] ++
  Scheduler.linkBytes.data.toList ++ [0xbf,0xc0,7,0x10,0]

structure Text (m : Bytes) : Prop where
  call : ServiceLoader.block m 0x1003d5 5 = callBytes
  entry : ServiceLoader.block m 0x11e160 130 = entryBytes

/-- Each constructor stands for one fixed instruction, not a loop. -/
inductive Op where
  | call | base | nop | first | bump | second | cmpEnd | again
  | cursor | target | zero | inc | stride | copy | mask | lea | store | cmpCount | back | greeting
  deriving Repr, DecidableEq

structure S where
  pc : Nat
  mem : Mem
  sp : Nat
  ax : Nat
  cx : Nat
  dx : Nat
  di : Nat
  zf : Bool

def start (x : XSt) : S := ⟨0x1003d5, x.m.mem, x.r RSP, x.r 0, x.r 1, x.r 2, x.r 7, x.zf⟩

/-- Ordered intermediate stores. No assumption of clean GP or stack RAM. -/
def cleared (m : Mem) : Nat → Mem
  | 0 => m
  | k+1 => X86.upd (X86.upd (cleared m k) (0x600000+16*k) 0) (0x600008+16*k) 0

def linked (m : Mem) : Nat → Mem
  | 0 => X86.upd (cleared m 256) 0x6001e0 124
  | k+1 => X86.upd (linked m k) (0x600218+32*k) (64+4*((k+1)%16))

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
