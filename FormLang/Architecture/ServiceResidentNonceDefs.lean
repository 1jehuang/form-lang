import FormLang.Architecture.ServiceResidentHelloDefs
import FormLang.Architecture.ServiceResidentPackedBytes

/-! Byte-wide RX from the live greeting registers. The backing XSt supplies
packed RAM and the caller's untouched registers. Status and RX indices are
separate. A missing status is modeled by a quiet sample, never a free byte.
Only successful instruction fetches and successful port/byte accesses are
modeled, not physical elapsed time, exceptions or device delivery. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64

def code : List UInt8 :=
  [0xbf,0x08,0xb4,0x11,0x00,0xb9,0x40,0x42,0x0f,0x00,0xeb,0x10,
   0x0f,0x1f,0x80,0x00,0x00,0x00,0x00,0xa8,0x01,0x75,0x11,0x83,
   0xe9,0x01,0x74,0xca,0xba,0xfd,0x03,0x00,0x00,0xec,0xa8,0x1e,
   0x74,0xed,0xeb,0xbe,0x48,0x83,0xc7,0x01,0xba,0xf8,0x03,0x00,
   0x00,0xec,0x88,0x47,0xff,0x48,0x81,0xff,0x10,0xb4,0x11,0x00,
   0x75,0xc7,0x48,0x83,0x3d,0xa5,0xd1,0xff,0xff,0x00,0x74,0x9e]

structure Text (m : Prime.Mem) : Prop extends Hello.Text m where
  body : ServiceLoader.block (Prime.image m) 0x11e21d Nonce.code.length = Nonce.code

inductive Op where
  | address | limit | jump | nop | testReady | hit | dec | empty | statusPort | input
  | testError | clean | error | zero | ret | bump | dataPort | store | compare | again
  | inspect | reject
  deriving Repr, DecidableEq

structure S extends Hello.S where
  base : XSt
  rx : Nat

def start (x : XSt) (s : Hello.S) : S := ⟨s,x,0⟩

def stopped (pc : Nat) := pc = 0x11e265 ∨ pc = 0x1003da

instance (pc : Nat) : Decidable (stopped pc) := by unfold stopped; infer_instance

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
