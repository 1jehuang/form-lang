import FormLang.Stage2.RegisterGuestVectorStart
import FormLang.Stage2.RegisterGuestExprSpec

/-!
# Vector statement cut at `reserve`

The dispatch has already initialized `tmp`. The only writes up to
`reserve` come from evaluating a scalar operand. The live register tuple
at that label must be exactly the four words of the action's record.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open Isa SelfHost SelfHost.Stage1
open NamedParse (Names)
open NamedVector (Action)

structure Env (d : Dict) (ns vs : Names) (s : St) : Prop where
  sym : Symbols d ns vs s.mem
  p : 1500000 ≤ s.regs R.p
  pc : 10000 ≤ s.regs R.pc
  tmp : s.regs R.tmp = ns.length

structure Writes (s t : St) (bs : List Basic) : Prop where
  pc : t.regs R.pc = s.regs R.pc + 4*bs.length
  cursor : t.regs R.cursor = s.regs R.cursor
  count : t.regs R.count = s.regs R.count
  gap : t.regs R.gap = s.regs R.gap
  code : At t.mem (s.regs R.pc) (assemble (bs.map Instr.basic))
  same : ∀ i, (i < 5200 ∨ 5248 ≤ i) → (i < s.regs R.pc ∨ t.regs R.pc ≤ i) → t.mem i = s.mem i

def payload (t : St) := [t.regs R.op, t.regs R.target, t.regs R.left, t.regs R.item]

structure Staged {n m : Nat} (s t : St) (k : Nat) (a : Action n m) : Prop
    extends Writes s t a.setup.code where
  p : t.regs R.p = s.regs R.p + 3*k
  link : t.regs R.link = a.slots
  record : payload t = a.record

def Stages {n m : Nat} (start : Cursor) (s : St) (k : Nat) (a : Action n m) : Prop :=
  ∃ t, Run start s B.reserve t ∧ Staged s t k a

variable {d : Dict} {ns vs : Names} {s t : St} {n m k : Nat}

theorem Writes.pure (pc : t.regs R.pc = s.regs R.pc) (cursor : t.regs R.cursor = s.regs R.cursor)
    (count : t.regs R.count = s.regs R.count) (gap : t.regs R.gap = s.regs R.gap)
    (mem : t.mem = s.mem) : Writes s t [] :=
  ⟨pc, cursor, count, gap, At_nil _ _, fun i _ _ => congrFun mem i⟩

theorem reg_self (s : St) (r : Fin 23) : setReg s r (s.regs r) = s := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases h : i = r
  · subst i; exact ite_eq_left rfl
  · exact ite_eq_right h

/-- The first guard on the right side, immediately after `name = [p]`. -/
def rhs : Cursor := B.vector_assignment.drop 4

def onRhs (s : St) (dst : Nat) : St :=
  let t := setReg s R.target dst
  let t := setReg t R.p (s.regs R.p + 6)
  setReg t R.name (s.mem (s.regs R.p + 6))

theorem Env.rhs (env : Env d ns vs s) (dst : Nat) : Env d ns vs (onRhs s dst) :=
  ⟨env.sym, Nat.le_trans env.p (Nat.le_add_right _ _), env.pc, env.tmp⟩

private theorem header (field : s.mem (s.regs R.name + 3) = 33 + n)
    (eq : s.mem (s.regs R.p + 3) = 61) : Run B.vector_assignment s rhs (onRhs s n) := by
  refine Run.assign ?_
  change Run _ (setReg s R.target (s.mem (s.regs R.name + 3) - 33)) _ _
  rw [field,Nat.add_sub_cancel_left]
  exact Run.no (decide_eq_false (not_not_intro eq)) (Run.assign (Run.assign Run.refl))

theorem prepend {a : Action n m} {dst : Nat}
    (field : s.mem (s.regs R.name + 3) = 33 + dst) (eq : s.mem (s.regs R.p + 3) = 61)
    (body : Stages rhs (onRhs s dst) k a) : Stages B.vector_assignment s (k+2) a := by
  obtain ⟨t,run,w⟩ := body
  refine ⟨t,(header field eq).trans run,
    ⟨w.pc,w.cursor,w.count,w.gap,w.code,w.same⟩,?_,w.link,w.record⟩
  have pos : t.regs R.p = s.regs R.p + 6 + 3*k := w.p
  omega

/-- Reaching the fifth RHS test excludes all three special tokens. -/
private theorem named (lo : 2000000 ≤ s.regs R.name) :
    Run rhs s (rhs.drop 4) s := by
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 91 by omega)) ?_
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 126 by omega)) ?_
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 1 by omega)) ?_
  exact Run.no (decide_eq_false (Nat.not_lt.mpr lo)) Run.refl

theorem vector (lo : 2000000 ≤ s.regs R.name) (hi : 33 ≤ s.mem (s.regs R.name + 3)) :
    Run rhs s B.vector_operator s :=
  (named lo).trans (Run.no (decide_eq_false (Nat.not_lt.mpr hi)) Run.refl)

theorem scalar (lo : 2000000 ≤ s.regs R.name) (hi : s.mem (s.regs R.name + 3) < 33) :
    Run rhs s B.scalar_value s :=
  (named lo).trans (Run.yes (l := .scalar_value) (decide_eq_true hi) Run.refl)

theorem literal (h : s.regs R.name = 1) : Run rhs s B.scalar_value s := by
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 91 by omega)) ?_
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 126 by omega)) ?_
  exact Run.yes (l := .scalar_value) (decide_eq_true h) Run.refl

theorem single (s : St) : Run B.single s B.reserve (setReg s R.link 1) :=
  Run.assign (Run.jump (l := .reserve) Run.refl)

end FormLang.Stage2.RegisterGuest.VectorExec
