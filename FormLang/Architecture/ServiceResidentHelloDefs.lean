import FormLang.Architecture.ServiceResidentPrimeGreet
import FormLang.Architecture.ServiceResidentTrafficPoll

/-! Project the greeting loop using immutable qword RAM. A successful IN
consumes one byte of the COM1 status stream. OUT records the transmitted
byte, without assuming delivery. All other devices are outside this window. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello

def bytes := "FORM16\n".toUTF8.toList

structure Text (m : Prime.Mem) : Prop where
  code : ServiceLoader.block (Prime.image m) 0x11e1e2 Prime.greetingCode.length = Prime.greetingCode
  data : ServiceLoader.block (Prime.image m) 0x1007c0 7 = bytes
  slot : m 0x11b018 = 0x1003da

inductive Op where
  | limit | jump | nop | testReady | hit | dec | empty | statusPort | input | testError
  | clean | zero | ret | bump | dataPort | load | write | compare | again
  deriving Repr, DecidableEq

structure S where
  pc : Nat
  sp : Nat
  ax : Nat
  cx : Nat
  dx : Nat
  di : Nat
  zf : Bool
  reads : Nat
  sent : List UInt8
  deriving Repr, DecidableEq

def start (u : Prime.S) : S := ⟨u.pc,u.sp,u.ax,u.cx,u.dx,u.di,u.zf,0,[]⟩

def stopped (pc : Nat) := pc = 0x11e21d ∨ pc = 0x1003da

instance (pc : Nat) : Decidable (stopped pc) := by unfold stopped; infer_instance

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
