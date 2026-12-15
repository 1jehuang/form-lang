import FormLang.Architecture.ServicePlatformVoluntaryDecode
import FormLang.Architecture.ServicePlatformFrontStep

/-! The saved-frame guard. A failed comparison skips the MOV that sets RDX. No IRQ or elapsed time is assumed. -/
namespace FormLang.Architecture.ServicePlatformVoluntaryStep
open Backend.X64 BootByteWalk
open BootSerialReturn (S jump)
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp start)
open ServicePlatformVoluntaryDecode (Op fetch)

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .cmp d n => {s with pc := nx, x := cmp x (x.m.mem (x.r RSP + d)) n}
  | .jne d => {s with pc := if x.zf then nx else jump nx d}
  | .jb d => {s with pc := if x.cf then jump nx d else nx}
  | .ja d => {s with pc := if !x.cf && !x.zf then jump nx d else nx}
  | .jae d => {s with pc := if x.cf then nx else jump nx d}
  | .keep => {s with pc := nx, x := x.set 2 (x.r 3)}

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act

def kept (x : XSt) := flags (x.set 2 (x.r 3)) true false

theorem range {m pc op n} (h : fetch m pc = some (op,n)) : 0x1002b7 ≤ pc ∧ pc < 0x1002fd := by
  unfold fetch at h
  split at h
  · assumption
  contradiction

#print axioms range
end FormLang.Architecture.ServicePlatformVoluntaryStep
