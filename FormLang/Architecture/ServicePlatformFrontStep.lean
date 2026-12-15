import FormLang.Architecture.ServicePlatformControl
import FormLang.Architecture.ServicePlatformFrontDecode
import FormLang.Architecture.ServicePlatformFrontSave

/-! The common non-timer SERVICE entry. No serial input is consulted before
    the outer CALL. The saved registers and return word use the same warm
    supervisor view as the previously checked row and reset. -/
namespace FormLang.Architecture.ServicePlatformFrontStep
open Backend.X64 BootByteWalk ServicePlatformFrontDecode
open BootSerialReturn (S jump)
open ServicePlatformFrontSave (flags)

def cmp (x : XSt) (a b : Nat) :=
  flags x (decide (a % 2^64 < b % 2^64)) (decide (a % 2^64 = b % 2^64))

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .cld => {s with pc := nx, x := BootInterrupt.cld x}
  | .cmpCS => {s with pc := nx, x := cmp x (x.m.mem (x.r RSP + 24)) 0x23}
  | .jne d => {s with pc := if x.zf then nx else jump nx d}
  | .push r => {s with pc := nx, x := exec1 (.push r) x}
  | .current => {s with pc := nx, x := x.set 3 (x.m.mem 0x101128)}
  | .lea => {s with pc := nx, x := x.set 0 ((x.r 3 + 0x3f50) % 2^64)}
  | .cmpStack => {s with pc := nx, x := cmp x (x.r RSP) (x.r 0)}
  | .root => {s with pc := nx, x := x.set 0 x.m.cr3}
  | .cmpRoot => {s with pc := nx, x := cmp x (x.r 0) (x.m.mem (x.r 3 + 8))}
  | .cmpVec => {s with pc := nx, x := cmp x (x.m.mem (x.r RSP + 120)) 0x20}
  | .call d => {s with pc := jump nx d, x := BootCallSite.call x nx}

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act
abbrev run (m : Bytes) := ServicePlatformControl.run (fetch m) act

def start (x : XSt) : S := ⟨x,0x100239,0,[]⟩

def enter (m : Bytes) (x : XSt) : Option S := do
  let u ← run m 28 (start x)
  guard (u.pc = 0x100383)
  return u

theorem entered {m : Bytes} {x : XSt} {u : S} (p : Path m (start x) u 28)
    (pc : u.pc = 0x100383) : enter m x = some u := by
  simp [enter,run,ServicePlatformControl.replay.mpr p,pc,guard]

#print axioms entered
end FormLang.Architecture.ServicePlatformFrontStep
