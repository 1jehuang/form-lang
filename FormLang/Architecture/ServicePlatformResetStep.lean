import FormLang.Architecture.ServicePlatformFrontStep
import FormLang.Architecture.ServicePlatformResetDecode

/-! The exit arm from the trace RET through the nested reset CALL. The
    serial log and read index are threaded without any new port operation.
    The data pointer load includes the cache effect of the ABI load. Other
    direct operands use the serial model’s flat word projection. -/
namespace FormLang.Architecture.ServicePlatformResetStep
open Backend.X64 BootByteWalk ServicePlatformResetDecode
open BootSerialReturn (S jump)
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp)

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .job => {s with pc := nx, x := x.set 7 (x.r 3)}
  | .peer => {s with pc := nx, x := x.set 6 (x.m.mem (x.r 3 + 16))}
  | .zero => {s with pc := nx, x := flags (x.set 2 0) false true}
  | .cmp n => {s with pc := nx, x := cmp x (x.m.mem (x.r RSP + 120)) n}
  | .je d => {s with pc := if x.zf then jump nx d else nx}
  | .jne d => {s with pc := if x.zf then nx else jump nx d}
  | .test => {s with pc := nx, x := flags x false (decide (x.r 2 % 2^64 = 0))}
  | .call d => {s with pc := jump nx d, x := BootCallSite.call x nx}
  | .sub =>
    let sp := wr ((x.r RSP : Int) - 8)
    {s with pc := nx, x := flags (x.set RSP sp) (decide (x.r RSP < 8)) (decide (sp = 0))}
  | .load =>
    let a := x.r 3 + 24
    {s with pc := nx, x := Dispatch.Low.touch (x.set 7 (x.m.mem a)) a}
  | .shr =>
    let p := x.r 7 % 2^64
    {s with pc := nx, x := flags (x.set 7 (p/8)) (decide (p/4%2=1)) (decide (p/8=0))}
  | .count => {s with pc := nx, x := x.set 6 1024}

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act
abbrev run (m : Bytes) := ServicePlatformControl.run (fetch m) act

def enter (m : Bytes) (t : S) : Option XSt := do
  let u ← run m 15 t
  guard (u.pc = 0x100cb0)
  return u.x

theorem entered {m : Bytes} {t u : S} (p : Path m t u 15) (pc : u.pc = 0x100cb0) :
    enter m t = some u.x := by
  simp [enter,run,ServicePlatformControl.replay.mpr p,pc,guard]

theorem quiet {m : Bytes} {t u : S} {j} (p : Path m t u j) :
    u.reads = t.reads ∧ u.log = t.log := by
  induction p with
  | refl => exact ⟨rfl,rfl⟩
  | @step s t op len n _ _ ih => cases op <;> exact ih

#print axioms entered
#print axioms quiet
end FormLang.Architecture.ServicePlatformResetStep
