import FormLang.Stage2.RegisterGuestBranchRows
import FormLang.Stage2.RegisterGuestExprSpec

/-!
# Gap-marked comparisons in the running register assembler

A single `<` or `>` needs a lookahead into the right operand. A second
`=` instead needs an adjacent, ungapped token. Neither the whitespace
before the operator nor that before the right operand is constrained.
-/
namespace FormLang.Stage2.RegisterGuest.Branch
open NamedControl (Cmp Test Form MarkedRow gap erase)
open NamedParse (Names Bytes expression expression_tokens ExprToken gotoKey ifKey)
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {a : Test ns.length} {x : Bytes}
  {m : Nat → Nat} {p : Nat} {s : St} {g : Bool} {c : Cmp}

def ending (x : Bytes) : MarkedRow := [(.name gotoKey,true),(.name x,true)]

theorem spelling (form : Form ns ts (.branch a x)) :
    ∃ xs ys g, ts = (.name ifKey,false) :: (xs ++ (a.cmp.spelling g ++ (ys ++ ending x))) ∧
      gap xs = true ∧ erase xs = expression ns a.lhs ∧ erase ys = expression ns a.rhs := by
  obtain ⟨body, rfl, xs, ys, g, rfl, rest⟩ := form
  exact ⟨xs,ys,g,by simp only [List.append_assoc,ending],rest⟩

/-- An expression cannot begin with an adjacent colon or with the `=` of
an extended comparison. A name carries a trie address, not a byte. -/
theorem expr_head {e : NamedScalar.Expr ns.length true} (sym : Symbols d ns vs m)
    (tape : Tape d m p ts) (spell : erase ts = expression ns e) : m p ≠ 58 ∧ m p ≠ 61 := by
  cases ts with
  | nil => cases e <;> simp [erase,expression] at spell
  | cons t ts =>
    have h : ExprToken ns t.1 := expression_tokens ns e _ (by rw [← spell]; exact .head _)
    rw [tape.1.code]
    cases tok : t.1 with
    | name y =>
      rw [tok] at h
      have := (sym.bounds y (sym.present y (.inl h))).1
      simp only [tag]; omega
    | lit | eol => simp [tag]
    | sym b =>
      rw [tok] at h
      simp only [ExprToken] at h
      simp only [tag]; omega

theorem condition_head (sym : Symbols d ns vs m) (tape : Tape d m p (ts ++ [lf]))
    (form : Form ns ts (.branch a x)) :
    m p = d ifKey ∧ m (p+1) = 0 ∧ m (p+3) ≠ 58 ∧ d x ≠ 0 := by
  obtain ⟨xs,ys,g,rfl,_,left,_⟩ := spelling form
  have line := (Tape.append_iff.mp tape).1
  obtain ⟨lhs,rest⟩ := Tape.append_iff.mp line.2
  have tail := (Tape.append_iff.mp (Tape.append_iff.mp rest).2).2
  exact ⟨line.1.code,line.1.gap,(expr_head sym lhs left).1,tail.2.1.name.2⟩

theorem first_gap (tape : Tape d m p ts) (space : gap ts = true) : m (p+1) ≠ 0 := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    change t.2 = true at space
    rw [tape.1.gap,space]; exact Nat.one_ne_zero

private def first : Cmp → Nat
  | .ne => 33 | .eq => 61 | .lt | .le => 60 | .gt | .ge => 62

private theorem first_code (tape : Tape d m p (c.spelling g)) : m p = first c := by
  cases c <;> exact tape.1.code

theorem cmp_stop (tape : Tape d m p (c.spelling g)) : m p ≠ 43 ∧ m p ≠ 45 := by
  rw [first_code tape]
  cases c <;> decide

private def save (s : St) (c : Cmp) : St :=
  setReg (setReg (setReg s R.target (s.regs R.left)) R.cmp (first c)) R.p (s.regs R.p + 3)

private def extra (s : St) : St :=
  setReg (setReg s R.cmp (s.regs R.cmp + 100)) R.p (s.regs R.p + 3)

private def decoded (s : St) (c : Cmp) : St :=
  match c with
  | .lt | .gt => save s c
  | _ => extra (save s c)

private def check : Cmp → Cursor
  | .eq | .ne => B.equals
  | _ => B.order

private theorem save_run (tape : Tape d s.mem (s.regs R.p) (c.spelling g)) :
    Run B.comparison s (check c) (save s c) := by
  have start : Run B.comparison s (B.comparison.drop 3) (save s c) := by
    rw [save,← first_code tape]
    exact Run.assign (Run.assign (Run.assign Run.refl))
  refine start.trans ?_
  cases c with
  | ne => exact Run.yes (l := .equals) rfl Run.refl
  | eq => exact Run.no rfl (Run.yes (l := .equals) rfl Run.refl)
  | lt | le => exact Run.no rfl (Run.no rfl (Run.yes (l := .order) rfl Run.refl))
  | gt | ge => exact Run.no rfl (Run.no rfl (Run.no rfl (Run.no rfl (Run.label Run.refl))))

private theorem equals_run (cell : Cell d s.mem (s.regs R.p) (.sym 61,false)) :
    Run B.equals s B.right (extra s) := by
  have eq : s.mem (s.regs R.p) = 61 := cell.code
  have adj : s.mem (s.regs R.p + 1) = 0 := cell.gap
  refine Run.no (decide_eq_false (not_not_intro eq)) ?_
  refine Run.no (decide_eq_false (not_not_intro adj)) ?_
  exact Run.assign (Run.assign (Run.label Run.refl))

private theorem order_eq (cell : Cell d s.mem (s.regs R.p) (.sym 61,false)) :
    Run B.order s B.right (extra s) := by
  have eq : s.mem (s.regs R.p) = 61 := cell.code
  exact Run.no (decide_eq_false (not_not_intro eq)) (Run.label (equals_run cell))

private theorem decode_run (tape : Tape d s.mem (s.regs R.p) (c.spelling g))
    (stop : s.mem (s.regs R.p + 3*(c.spelling g).length) ≠ 61) :
    Run B.comparison s B.right (decoded s c) := by
  refine (save_run tape).trans ?_
  cases c with
  | lt | gt => exact Run.yes (l := .right) (decide_eq_true stop) Run.refl
  | le | ge => exact order_eq tape.2.1
  | ne | eq => exact equals_run tape.2.1

/-- `target` holds the first source throughout mode four. `tmp` is not
reset between operands. `stop` supplies the single-token lookahead for
the two short comparison spellings. -/
theorem comparison (tape : Tape d s.mem (s.regs R.p) (c.spelling g))
    (stop : s.mem (s.regs R.p + 3*(c.spelling g).length) ≠ 61) :
    ∃ t, Run B.comparison s B.expression t ∧ Emitted s t (c.spelling g) [] [] ∧
      t.mem = s.mem ∧ t.regs R.target = s.regs R.left ∧ t.regs R.cmp = c.tag ∧
      t.regs R.tmp = s.regs R.tmp ∧ t.regs R.mode = 4 := by
  refine ⟨setReg (decoded s c) R.mode 4, (decode_run tape stop).trans ?_, ?_⟩
  · exact Run.assign (Run.jump (l := .expression) Run.refl)
  · cases c <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,At_nil _ _,At_nil _ _,fun _ _ _ _ => rfl⟩,
      rfl,rfl,rfl,rfl,rfl⟩

end FormLang.Stage2.RegisterGuest.Branch
