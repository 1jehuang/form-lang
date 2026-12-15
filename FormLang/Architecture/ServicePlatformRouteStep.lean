import FormLang.Architecture.ServicePlatformRouteDecode
import FormLang.Architecture.ServicePlatformRouteSample
import FormLang.Architecture.ServicePlatformFrontStep

/-! Instruction replay at trace_result between the outer CALL and first formatting
    instruction. As in BootSerialReturn, operands are read from the live word view. -/
namespace FormLang.Architecture.ServicePlatformRouteStep
open Backend.X64 BootByteWalk ServicePlatformRouteDecode
open BootSerialReturn (S jump)

def act (op : Op) (len : Nat) (s : S) : S :=
  let nx := s.pc + len
  let x := s.x
  match op with
  | .cmp base disp imm =>
    let v := x.m.mem (x.r base + disp) % 2^64
    {s with pc := nx, x := {x with cf := decide (v < imm), zf := decide (v = imm)}}
  | .load base disp => {s with pc := nx, x := x.set 6 (x.m.mem (x.r base + disp))}
  | .je d => {s with pc := if x.zf then jump nx d else nx}
  | .jne d => {s with pc := if x.zf then nx else jump nx d}
  | .ja d => {s with pc := if !x.cf && !x.zf then jump nx d else nx}

abbrev Path (m : Bytes) := ServicePlatformControl.Path (fetch m) act
abbrev run (m : Bytes) := ServicePlatformControl.run (fetch m) act

variable {m : Bytes} {s t u : S} {n k : Nat}

theorem Path.trans (p : Path m s t n) (q : Path m t u k) : Path m s u (n+k) :=
  ServicePlatformControl.Path.trans p q

theorem replay : run m n s = some t ↔ Path m s t n := ServicePlatformControl.replay

def beginAt (x : XSt) : S := ⟨ServicePlatformRouteSample.called x,0x100383,0,[]⟩

/-- Status one branches to the row at instruction 11. Status zero has a further
    value check. Yield, skip and failure PCs are not accepted as receipt entries. -/
def guardAt (m : Bytes) (input : S) : Option S := do
  let s ← run m 11 input
  let t ← if s.pc = 0x1003c1 then run m 2 s else some s
  guard (t.pc = 0x1003cc)
  return t

/-- Standalone guard starting at the reference CALL. -/
def enter (m : Bytes) (x : XSt) := guardAt m (beginAt x)

/-- Synchronous handler from the common interrupt PC through the live guard. -/
def handler (m : Bytes) (x : XSt) : Option S := do
  let input ← ServicePlatformFrontStep.enter m x
  guardAt m input

theorem guarded (p : Path m t s 11) (pc : s.pc = 0x1003cc) : guardAt m t = some s := by
  simp [guardAt, replay.mpr p, pc, guard]

theorem entered {x} (p : Path m (beginAt x) s 11) (pc : s.pc = 0x1003cc) :
    enter m x = some s := guarded p pc

#print axioms Path.trans
#print axioms replay
#print axioms guarded
#print axioms entered
end FormLang.Architecture.ServicePlatformRouteStep
