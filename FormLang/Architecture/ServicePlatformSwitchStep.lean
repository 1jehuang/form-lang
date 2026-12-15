import FormLang.Architecture.ServicePlatformSwitchDecode
import FormLang.Architecture.ServicePlatformFirstSwitch
import FormLang.Architecture.ServicePlatformFirstWrites

/-! Decoded supervisor setup. The warmed CPU and byte walk agree at the slot restore boundary.
Arithmetic follows the named stack projection, with no wrap proved for the live jobs. -/
namespace FormLang.Architecture.ServicePlatformSwitchStep
open Backend.X64 BootByteWalk
open ServicePlatformFirstSwitch ServicePlatformFirstSplit
open ServicePlatformFirstWrites (put)
open ServicePlatformSwitchDecode (Op decode)

structure State where
  x : XSt
  pc : Nat
  ram : Bytes

/-- Root publication and the following load share one byte store. The CR3
instruction uses the value in RCX, never the expected tenant root. -/
def act (op : Op) (len : Nat) (s : State) : State :=
  let pc := s.pc + len
  match op with
  | .select v => {s with x := select s.x v, pc}
  | .jump d => {s with pc := pc + d}
  | .publish a => {s with ram := put s.ram a (s.x.r 0), pc}
  | .load d => {s with x := s.x.set 1 (word s.ram (s.x.r 0 + d)), pc}
  | .root => {s with x := {s.x with m := (X86.step (.movCr3 1) s.x.m).1}, pc}
  | .stack d => {s with x := stack s.x d, pc}
  | .save a => {s with ram := put s.ram a (s.x.r RSP), pc}
  | .lower d => {s with x := lower s.x d, pc}

def run : Nat → List UInt8 → State → Option (List UInt8 × State)
  | 0, bs, s => some (bs,s)
  | n+1, bs, s => do
    let (op,len,tail) ← decode bs
    run n tail (act op len s)

/-- One translated window. Never consume bytes across the CR3 boundary. -/
def window (pc dst n : Nat) (code : ByteArray) (x : XSt) (m : Bytes) : Option (XSt × Bytes) := do
  let (tail,s) ← run n code.data.toList ⟨x,pc,m⟩
  guard (tail.isEmpty && s.pc == dst)
  return (s.x,s.ram)

private theorem close {pc dst n code x m y b}
    (p : run n (ByteArray.data code).toList ⟨x,pc,m⟩ = some ([],⟨y,dst,b⟩)) :
    window pc dst n code x m = some (y,b) := by
  simp [window,p,guard]

theorem gate (x : XSt) (m : Bytes) : window 0x10011b 0x100337 2 PairedImage.firstJob x m =
    some (select x 0x109000,m) := by
  apply close
  rfl

theorem publish (x : XSt) (m : Bytes) :
    let b := put m 0x101128 (x.r 0)
    window 0x100337 0x100346 3 before x m = some (switch x (word b (x.r 0+8)),b) := by
  apply close
  rfl

theorem arm (x : XSt) (m : Bytes) :
    let y := stack x 16384
    window 0x100346 0x10035c 3 after x m = some (lower y 176,put m 0x1010c4 (y.r RSP)) := by
  apply close
  rfl

#print axioms gate
#print axioms publish
#print axioms arm
end FormLang.Architecture.ServicePlatformSwitchStep
