import FormLang.Architecture.ServicePlatformRouteDecode
import FormLang.Architecture.ServicePlatformRouteSample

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

inductive Path (m : Bytes) : S → S → Nat → Prop where
  | refl (s) : Path m s s 0
  | step {s t op len n} : fetch m s.pc = some (op,len) → Path m (act op len s) t n →
      Path m s t (n+1)

variable {m : Bytes} {s t u : S} {n k : Nat}

theorem Path.trans (p : Path m s t n) (q : Path m t u k) : Path m s u (n+k) := by
  induction p with
  | refl => simpa using q
  | step f _ ih => rw [Nat.add_right_comm]; exact .step f (ih q)

def run (m : Bytes) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => do
    let (op,len) ← fetch m s.pc
    run m n (act op len s)

theorem replay : run m n s = some t ↔ Path m s t n := by
  induction n generalizing s with
  | zero =>
    constructor
    · intro h; cases Option.some.inj h; exact .refl _
    · intro h; cases h; rfl
  | succ n ih =>
    constructor
    · intro h
      rw [run] at h
      cases e : fetch m s.pc with
      | none => rw [e] at h; contradiction
      | some p =>
        obtain ⟨op,len⟩ := p
        rw [e] at h
        exact .step e (ih.mp h)
    · intro h; cases h with
      | step f r => rw [run,f]; exact ih.mpr r

def beginAt (x : XSt) : S := ⟨ServicePlatformRouteSample.called x,0x100383,0,[]⟩

/-- Status one branches to the row at instruction 11. Status zero has a further
    value check. Yield, skip and failure PCs are not accepted as receipt entries. -/
def enter (m : Bytes) (x : XSt) : Option S := do
  let s ← run m 11 (beginAt x)
  let t ← if s.pc = 0x1003c1 then run m 2 s else some s
  guard (t.pc = 0x1003cc)
  return t

theorem entered {x} (p : Path m (beginAt x) s 11) (pc : s.pc = 0x1003cc) :
    enter m x = some s := by
  simp [enter, replay.mpr p, pc, guard]

#print axioms Path.trans
#print axioms replay
#print axioms entered
end FormLang.Architecture.ServicePlatformRouteStep
