import FormLang.Stage2.RegisterGuestVectorStage

/-!
# The eight binary vector opcodes

Each missed test in `vector_binary` overwrites the same scratch register.
We prove the path for a chain of those tests, then use the concrete chain
by definitional equality. Only the last test is inverted in the source.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open Simd (Bin)
open NamedVector (Action)

private structure Test where
  byte : Fin (2^64)
  code : Fin (2^64)
  dest : Label

private def tests : List Test :=
  [⟨43,22,.vector_rhs⟩, ⟨45,23,.vector_rhs⟩, ⟨42,24,.vector_rhs⟩,
   ⟨38,25,.vector_rhs⟩, ⟨124,26,.vector_rhs⟩, ⟨94,27,.vector_rhs⟩, ⟨60,28,.shift⟩]

private def chain : List Test → Cursor
  | [] => .scalar (.assign R.op (.lit 29)) ::
    .branch ⟨.reg R.ch, .ne, .lit 62⟩ Label.halt.bytes :: .label Label.shift.bytes :: B.shift
  | t :: ts => .scalar (.assign R.op (.lit t.code)) ::
    .branch ⟨.reg R.ch, .eq, .lit t.byte⟩ t.dest.bytes :: chain ts

private def pick (c : Nat) : List Test → Option (Label × Nat)
  | [] => if c = 62 then some (.shift,29) else none
  | t :: ts => if c = t.byte.val then some (t.dest,t.code.val) else pick c ts

private theorem overwrite (s : St) (v w : Nat) :
    setReg (setReg s R.op v) R.op w = setReg s R.op w := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.op <;> simp [setReg,h]

private theorem chain_run {s : St} {l : Label} {op : Nat} (ts : List Test)
    (hit : pick (s.regs R.ch) ts = some (l,op)) (old : Nat) :
    Run (chain ts) (setReg s R.op old) l.cursor (setReg s R.op op) := by
  induction ts generalizing old with
  | nil =>
    rw [pick] at hit
    split at hit
    · rename_i eq
      cases hit
      refine Run.assign ?_
      change Run _ (setReg (setReg s R.op old) R.op 29) _ _
      rw [overwrite]
      exact Run.no (decide_eq_false (not_not_intro eq)) (Run.label Run.refl)
    · contradiction
  | cons t ts ih =>
    refine Run.assign ?_
    change Run _ (setReg (setReg s R.op old) R.op t.code.val) _ _
    rw [overwrite]
    rw [pick] at hit
    split at hit
    · rename_i eq
      cases hit
      exact Run.yes (l := t.dest) (decide_eq_true eq) Run.refl
    · rename_i ne
      exact Run.no (decide_eq_false ne) (ih hit _)

def byte : Bin → Nat
  | .add => 43 | .sub => 45 | .mul => 42 | .band => 38
  | .bor => 124 | .bxor => 94 | .shl => 60 | .shr => 62

def opcode : Bin → Nat
  | .add => 22 | .sub => 23 | .mul => 24 | .band => 25
  | .bor => 26 | .bxor => 27 | .shl => 28 | .shr => 29

def doubled : Bin → Bool
  | .shl | .shr => true
  | _ => false

theorem signs (f : Bin) : NamedVector.signs f =
    .sym (byte f) :: (if doubled f then [.sym (byte f)] else []) := by cases f <;> rfl

theorem nonlf (f : Bin) : byte f ≠ 10 := by cases f <;> decide

theorem shift_eq {n m} (dst x y : Fin m) (f : Bin) :
    (Action.assign (n := n) dst (.bin f x y)).shift = doubled f := by cases f <;> rfl

theorem binary_record {n m} (dst x y : Fin m) (f : Bin) :
    (Action.assign (n := n) dst (.bin f x y)).record = [opcode f, dst.val, x.val, y.val] := by
  cases f <;> rfl

theorem decode {s : St} (f : Bin) (ch : s.regs R.ch = byte f) :
    Run B.vector_binary s (if doubled f then B.shift else B.vector_rhs) (setReg s R.op (opcode f)) := by
  let dest := if doubled f then Label.shift else Label.vector_rhs
  have ok : pick (s.regs R.ch) tests = some (dest,opcode f) := by rw [ch]; cases f <;> rfl
  have path := chain_run (s := s) tests ok (s.regs R.op)
  rw [reg_self, show dest.cursor = (if doubled f then B.shift else B.vector_rhs) by
    unfold dest; split <;> rfl] at path
  exact path

theorem shift {s : St} (same : s.mem (s.regs R.p + 3) = s.regs R.ch)
    (tight : s.mem (s.regs R.p + 3 + 1) = 0) :
    Run B.shift s B.vector_rhs (setReg s R.p (s.regs R.p + 3)) :=
  Run.assign (Run.no (decide_eq_false (not_not_intro same))
    (Run.no (decide_eq_false (not_not_intro tight)) (Run.label Run.refl)))

end FormLang.Stage2.RegisterGuest.VectorExec
