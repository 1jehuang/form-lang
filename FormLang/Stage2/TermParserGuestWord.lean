import FormLang.Stage2.TermParserGuestRecords
import FormLang.Stage2.TermParserGuestRun

/-!
# Wrapping machine simulation of slot 10 commands

The rolling key and reflected field shifts are *not* required to fit in
natural arithmetic. Their concrete one- and two-record translations are
proved directly, including the unnamed intermediate register. For all
other commands the sole condition is absence of carry during the reached
records of that command. The condition does not mention the source text,
any branch choice by the parser's client, or the return state.
-/
namespace FormLang.Stage2.TermParserGuest
open NamedControl Isa
open NamedScalar (view)
open LinuxExec (next effect)

/-- Check only the reached adds within a bounded record prefix. -/
def Clean (code : List Instr) (pc : Int) (s : MSt) (n : Nat) : Prop :=
  ∀ ⦃j t k d a b⦄, Records code pc s j t k → k < n →
    fetch code j = some (.basic (.add d a b)) → t.regs a + t.regs b < 2^64

def shift : Cursor → Bool
  | .scalar line :: _ => wraps line
  | _ => false

def rows (s : St) : Cursor → Nat
  | [] | .label _ :: _ => 0
  | .scalar l :: _ => l.cost.get .instr
  | .jump _ :: _ => 1
  | .branch a _ :: _ => (a.cost (a.holds s)).get .instr

/-- Local addition safety. A wrapping record prefix is allowed before
*every* ordinary command. This matters after the first reflection bit. -/
def Safe (initial : MSt) : Prop :=
  ∀ ⦃q s k⦄, Here B.entry q → shift q = false →
    Records program.code 0 initial (offset B.entry q) s k →
    Clean program.code (offset B.entry q) s (rows (view 23 s) q)

variable {code : List Instr} {pc dst : Int} {s t : MSt} {c : Cost Res}

private theorem agrees {i : Instr} (f : fetch code pc = some i)
    (cleared : ∀ ⦃d a b⦄, fetch code pc = some (.basic (.add d a b)) →
      s.regs a + s.regs b < 2^64) : effect s i = (stepI i pc s).2.1 := by
  cases i with
  | basic b =>
    cases b with
    | add => simp only [effect,AffineGuest.act,AffineGuest.plus,Nat.mod_eq_of_lt (cleared f),stepI,execB]
    | _ => rfl
  | _ => rfl

private theorem clean_records (run : Steps code pc s dst t c) (safe : Clean code pc s (c.get .instr)) :
    Records code pc s dst t (c.get .instr) := by
  induction run with
  | refl => exact .refl
  | @step p a i p' a' d stop b k f exec _ ih =>
    have count := stepI_instr i p a
    rw [exec] at count
    have one : d.get .instr = 1 := count
    rw [Cost.add_get,one,Nat.add_comm] at safe ⊢
    have same := agrees f (s := a) (fun _ _ _ h => safe .refl (by omega) h)
    rw [exec] at same
    have move : next p a i = p' := congrArg Prod.fst exec
    have fresh : effect a i = a' := same
    refine .step f ?_
    rw [move,fresh]
    apply ih
    intro j u n d x y path lt read
    rw [← move,← fresh] at path
    exact safe (.step f path) (Nat.succ_lt_succ lt) read

private theorem add_view (s : MSt) (d a b : Fin 23) :
    view 23 (effect s (.basic (.add d.val a.val b.val))) =
      setReg (view 23 s) d ((s.regs a.val + s.regs b.val) % 2^64) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  simp only [effect,AffineGuest.act,AffineGuest.plus,view,setReg,upd,Fin.ext_iff]

private theorem pair_view (s : MSt) (d a b x : Fin 23) :
    view 23 (effect (effect s (.basic (.add 23 a.val b.val))) (.basic (.add d.val 23 x.val))) =
      setReg (view 23 s) d ((s.regs a.val + s.regs b.val + s.regs x.val) % 2^64) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  simp only [effect,AffineGuest.act,AffineGuest.plus,view,setReg,upd,Fin.ext_iff,
    ite_eq_right (Nat.ne_of_lt x.isLt),ite_eq_right (Nat.ne_of_lt r.isLt),ite_true,Nat.mod_add_mod]

private theorem wrapped {l : NamedScalar.Line 23} {k : Nat} (big : wraps l = true)
    (placed : CodeAt code k (l.expand.code.map Instr.basic)) (s : MSt) (tail : Cursor) :
    ∃ u, Records code k s (↑(k + (Cmd.scalar l).width) : Int) u (l.cost.get .instr) ∧
      view 23 u = post (.scalar l :: tail) (view 23 s) (l.eval (view 23 s)) := by
  have shape := big
  unfold wraps at shape
  split at shape
  · rename_i d a b
    change CodeAt code k [.basic (.add d.val a.val b.val)] at placed
    change ∃ u, Records code k s (↑(k+1) : Int) u 1 ∧ _
    rw [Int.natCast_add,Int.natCast_one]
    refine ⟨_,.step placed.one .refl,?_⟩
    simp only [post,assigned,big,ite_true]
    exact add_view s d a b
  · rename_i d a b x
    change CodeAt code k ([.basic (.add 23 a.val b.val)] ++ [.basic (.add d.val 23 x.val)]) at placed
    change ∃ u, Records code k s (↑(k+2) : Int) u 2 ∧ _
    rw [show (↑(k+2) : Int) = (k : Int)+1+1 by omega]
    refine ⟨_,.step placed.left.one (.step placed.right.one .refl),?_⟩
    simp only [post,assigned,big,ite_true]
    exact pair_view s d a b x
  · contradiction

variable {p q : Cursor} {a b : St}

private theorem row_count (step : Step B.entry p a q b c) : rows a p = c.get .instr := by
  cases step with
  | yes _ hit => simp only [rows,hit]
  | no miss => simp only [rows,miss]
  | _ => rfl

private theorem ordinary (step : Step B.entry p a q b c) (regular : shift p = false) :
    post p a b = b := by
  cases step with
  | @scalar l =>
    cases l with
    | store => rfl
    | assign => simp only [shift] at regular; simp only [post,assigned,regular,Bool.false_eq_true,ite_false]; rfl
  | _ => rfl

/-- A single command at its real offset, including conditional fall-through
and labels, advances by exactly its retired record count. -/
theorem step_records {initial : MSt} {k : Nat} (step : Step B.entry p (view 23 s) q b c)
    (ok : Valid B.entry) (here : Here B.entry p) (safe : Safe initial)
    (past : Records program.code 0 initial (offset B.entry p) s k) :
    Here B.entry q ∧ ∃ t, Records program.code (offset B.entry p) s (offset B.entry q) t
      (c.get .instr) ∧ view 23 t = post p (view 23 s) b := by
  obtain ⟨there,u,run,eq⟩ := step.simulate ok here (s := s) rfl
  refine ⟨there,?_⟩
  cases big : shift p with
  | false =>
    have clean := safe here big past
    rw [row_count step] at clean
    exact ⟨u,clean_records run clean,eq.trans (ordinary step big).symm⟩
  | true =>
    cases step with
    | @scalar line =>
      obtain ⟨pre,loc⟩ := here
      have last : offset B.entry q = size pre + (Cmd.scalar line).width := by
        rw [loc,offset,size_append,size]; omega
      rw [offset_at loc,last]
      exact wrapped (l := line) big (code_at loc) s q
    | _ => exact False.elim (Bool.false_ne_true big)

end FormLang.Stage2.TermParserGuest
