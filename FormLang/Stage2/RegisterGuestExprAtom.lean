import FormLang.Stage2.RegisterGuestExprWrite

/-! `atom`, `constant`, arithmetic `combine`, and left-fold dispatch. -/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa NamedScalar
open NamedParse (Names)

variable {s : St} {d : Dict} {ns vs : Names} {base dest a v : Nat} {bind : Bool}

/-- The token cursor advances before *any* of the atom-kind tests. -/
def read (s : St) : St :=
  setReg (setReg s R.item (s.mem (s.regs R.p))) R.p (s.regs R.p + 3)

theorem atom_open (room : s.regs R.pc < 75536) (tok : s.mem (s.regs R.p) = 91) :
    Run B.atom s B.open (read s) := by
  refine Run.no (decide_eq_false (Nat.not_le.mpr room)) ?_
  exact Run.assign (Run.assign (Run.yes (l := .open) (decide_eq_true tok) Run.refl))

theorem atom_constant (room : s.regs R.pc < 75536) (tok : s.mem (s.regs R.p) = 1) :
    Run B.atom s B.constant (read s) := by
  have ne : s.mem (s.regs R.p) ≠ 91 := by omega
  refine Run.no (decide_eq_false (Nat.not_le.mpr room)) ?_
  refine Run.assign (Run.assign (Run.no (decide_eq_false ne) ?_))
  exact Run.yes (l := .constant) (decide_eq_true tok) Run.refl

private def regState (s : St) : St :=
  setReg (read s) R.item (s.mem (s.mem (s.regs R.p) + 3) - 1)

private theorem atom_register (room : s.regs R.pc < 75536) (name : 2000000 ≤ s.mem (s.regs R.p))
    (live : s.mem (s.mem (s.regs R.p) + 3) ≠ 0) (scalar : s.mem (s.mem (s.regs R.p) + 3) < 33) :
    Run B.atom s B.combine (regState s) := by
  have noOpen : s.mem (s.regs R.p) ≠ 91 := by omega
  have noLit : s.mem (s.regs R.p) ≠ 1 := by omega
  refine Run.no (decide_eq_false (Nat.not_le.mpr room)) ?_
  refine Run.assign (Run.assign (Run.no (decide_eq_false noOpen) ?_))
  refine Run.no (decide_eq_false noLit) (Run.no (decide_eq_false (Nat.not_lt.mpr name)) ?_)
  refine Run.no (decide_eq_false live) (Run.no (decide_eq_false (Nat.not_le.mpr scalar)) ?_)
  exact Run.assign (Run.jump (l := .combine) Run.refl)

theorem register (i : Fin ns.length) (sym : Symbols d ns vs s.mem)
    (text : s.mem (s.regs R.p) = d (ns.get i)) (room : s.regs R.pc < 75536)
    (tmp : s.regs R.tmp = base) :
    ∃ t, Run B.atom s B.combine t ∧ Reduced s t 1 [] i.val base := by
  have low : 2000000 ≤ s.mem (s.regs R.p) := by
    rw [text]; exact (sym.bounds _ (sym.present _ (.inl (List.get_mem ns i)))).1
  have home : s.mem (s.mem (s.regs R.p) + 3) = i.val + 1 := by rw [text,sym.scalar]
  have bound := sym.table.2.1
  refine ⟨_, atom_register room low (by omega) (by omega), Delta.plain rfl rfl ?_ rfl,
    rfl, rfl, rfl, fun _ => rfl, ?_, tmp⟩
  · intro r free
    have p : r ≠ R.p := fun eq => free (by rw [eq]; decide)
    have item : r ≠ R.item := fun eq => free (by rw [eq]; decide)
    simp [regState, read, setReg, p, item]
  · change s.mem (s.mem (s.regs R.p) + 3) - 1 = i.val
    rw [home]; rfl

private def litState (s : St) : St :=
  setReg (setReg (read s) R.item (s.regs R.tmp)) R.tmp (s.regs R.tmp + 1)

private theorem constant_write (space : s.regs R.tmp < 27) (payload : s.mem (s.regs R.p + 2) = v)
    (apart : s.regs R.pc < s.regs R.p) :
    Run B.constant (read s) B.write_value (stage (litState s) 0 v 0) := by
  have load : upd s.mem (s.regs R.pc) 0 (s.regs R.p + 3 - 1) = v := by
    rw [upd, ite_eq_right (by omega), show s.regs R.p + 3 - 1 = s.regs R.p + 2 by omega, payload]
  rw [← load]
  refine Run.no (decide_eq_false (Nat.not_le.mpr space)) ?_
  iterate 2 refine Run.assign ?_
  iterate 3 refine Run.store ?_
  exact Run.jump (l := .write_value) Run.refl

theorem literal (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc < 75536) (tok : s.mem (s.regs R.p) = 1)
    (payload : s.mem (s.regs R.p + 2) = v) (tmp : s.regs R.tmp = base) (space : base < 27)
    (sel : Select s 1 base dest bind) :
    ∃ t, Run B.atom s (written bind) t ∧ Reduced s t 1 [.li dest v] base (base+1) := by
  have r : Reduced s (litState s) 1 [] base (base+1) := by
    refine ⟨Delta.plain rfl rfl ?_ rfl, rfl, rfl, rfl, fun _ => rfl, tmp, congrArg (·+1) tmp⟩
    intro r free
    have p : r ≠ R.p := fun eq => free (by rw [eq]; decide)
    have item : r ≠ R.item := fun eq => free (by rw [eq]; decide)
    have t : r ≠ R.tmp := fun eq => free (by rw [eq]; decide)
    simp [litState, read, setReg, p, item, t]
  exact r.write (i := .li dest v) ((atom_constant room tok).trans
    (constant_write (by omega) payload (by omega))) sel lo pc (show s.regs R.pc < 75672 by omega) rfl

/-- `first` considers both arithmetic tokens before the stack test. -/
private def plus (s : St) : St := setReg (setReg s R.left (s.regs R.item)) R.op 1

def minus (s : St) : St := setReg (plus s) R.op 2

theorem first_result (zero : s.regs R.op = 0) (stop : s.mem (s.regs R.p) ≠ 43 ∧
    s.mem (s.regs R.p) ≠ 45) (outer : s.regs R.sp = 5200) : Run B.combine s B.result (minus s) := by
  refine Run.yes (l := .first) (decide_eq_true zero) ?_
  refine Run.assign (Run.assign (Run.no (decide_eq_false stop.1) ?_))
  refine Run.assign (Run.no (decide_eq_false stop.2) ?_)
  exact Run.yes (l := .result) (decide_eq_true outer) Run.refl

theorem first_close (zero : s.regs R.op = 0) (close : s.mem (s.regs R.p) = 93)
    (inner : s.regs R.sp ≠ 5200) : Run B.combine s B.close (minus s) := by
  have add : s.mem (s.regs R.p) ≠ 43 := by omega
  have sub : s.mem (s.regs R.p) ≠ 45 := by omega
  refine Run.yes (l := .first) (decide_eq_true zero) ?_
  refine Run.assign (Run.assign (Run.no (decide_eq_false add) ?_))
  exact Run.assign (Run.no (decide_eq_false sub) (Run.no (decide_eq_false inner) Run.refl))

def byte : Op → Nat | .add => 43 | .sub => 45

def opcode : Op → Nat | .add => 1 | .sub => 2

theorem byte_ne (o : Op) : byte o ≠ 10 := by cases o <;> decide

theorem opcode_ne (o : Op) : opcode o ≠ 0 := by cases o <;> decide

theorem op_encode (o : Op) (dest x y : Nat) :
    encode (.basic (o.instr dest x y)) = [opcode o,dest,x,y] := by cases o <;> rfl

private def shift (s : St) (o : Op) : St :=
  setReg (match o with | .add => plus s | .sub => minus s) R.p (s.regs R.p + 3)

private theorem shift_run (o : Op) (zero : s.regs R.op = 0) (tok : s.mem (s.regs R.p) = byte o) :
    Run B.combine s B.atom (shift s o) := by
  refine Run.yes (l := .first) (decide_eq_true zero) ?_
  refine Run.assign (Run.assign ?_)
  cases o with
  | add =>
    exact Run.yes (l := .operator) (decide_eq_true tok)
      (Run.assign (Run.jump (l := .atom) Run.refl))
  | sub =>
    have ne : s.mem (s.regs R.p) ≠ 43 := by rw [tok]; decide
    refine Run.no (decide_eq_false ne) (Run.assign ?_)
    exact Run.yes (l := .operator) (decide_eq_true tok)
      (Run.assign (Run.jump (l := .atom) Run.refl))

structure Shifted (s t : St) (o : Op) : Prop extends Delta s t (s.regs R.sp) 1 [] where
  sp : t.regs R.sp = s.regs R.sp
  op : t.regs R.op = opcode o
  dst : t.regs R.dst = s.regs R.dst
  left : t.regs R.left = s.regs R.item
  tmp : t.regs R.tmp = s.regs R.tmp

theorem operator_run (o : Op) (zero : s.regs R.op = 0) (tok : s.mem (s.regs R.p) = byte o) :
    ∃ t, Run B.combine s B.atom t ∧ Shifted s t o := by
  refine ⟨_, shift_run o zero tok, ?_⟩
  have free : ∀ r, Free r → (shift s o).regs r = s.regs r := by
    intro r hr
    have p : r ≠ R.p := fun eq => hr (by rw [eq]; decide)
    have l : r ≠ R.left := fun eq => hr (by rw [eq]; decide)
    have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
    cases o <;> simp [shift,plus,minus,setReg,p,l,op]
  cases o <;> exact ⟨Delta.plain rfl rfl free rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The source operands are sampled before `item` and `op` are overwritten. -/
def calcState (s : St) : St :=
  setReg (setReg (setReg s R.tmp (s.regs R.dst + 1)) R.item (s.regs R.dst)) R.op 0

theorem combine_run (op : s.regs R.op ≠ 0) (space : s.regs R.dst < 27) :
    Run B.combine s B.write_value
      (stage (calcState s) (s.regs R.op) (s.regs R.left) (s.regs R.item)) := by
  refine Run.no (decide_eq_false op) (Run.no (decide_eq_false (Nat.not_le.mpr space)) ?_)
  refine Run.assign ?_
  iterate 3 refine Run.store ?_
  exact Run.assign (Run.assign (Run.jump (l := .write_value) Run.refl))

theorem calc_delta (s : St) : Delta s (calcState s) a 0 [] := by
  refine Delta.plain rfl rfl ?_ rfl
  intro r hr
  have t : r ≠ R.tmp := fun eq => hr (by rw [eq]; decide)
  have i : r ≠ R.item := fun eq => hr (by rw [eq]; decide)
  have op : r ≠ R.op := fun eq => hr (by rw [eq]; decide)
  simp [calcState,setReg,t,i,op]

end FormLang.Stage2.RegisterGuest.ExprExec
