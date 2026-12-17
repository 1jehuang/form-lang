import FormLang.Stage2.HostedCompileRun

/-!
# The actual proof gate of the hosted compiler

Only a one at 12005 allows this continuation to clear diagnostic 75.
All other flags refuse, including malformed status packets, stale error
fields, unknown job kinds and out-of-range parser diagnostics. This
statement does not assume that the called slot was trustworthy.
-/
namespace FormLang.Stage2.HostedCompile.Gate
open NamedControl
open NamedScalar (Expr)

variable {s : St} {v : Nat} {p : Code} {a : Test 23} {l : Label} {e : Expr 23 true}

def diagnostic (kind code : Nat) :=
  if kind = 3 then if code > 4 then 58 else 39 + code
  else if kind = 4 then if code > 9 then 58 else 43 + code
  else if code > 5 then 58 else 52 + code

def failure (err kind code : Nat) :=
  if err = 1 then 39
  else if err = 4 then if kind = 3 then 60 else 61
  else if err = 2 then diagnostic kind code else 58

def result (m : Nat → Nat) :=
  if m 12005 = 1 then 0 else failure (m 12006) (m 12007) (m 12008)

private theorem nonzero (err kind code : Nat) : failure err kind code ≠ 0 := by
  have both {p : Prop} [Decidable p] {a b : Nat} (left : a ≠ 0) (right : b ≠ 0) :
      (if p then a else b) ≠ 0 := by split <;> assumption
  unfold failure diagnostic
  repeat first | apply both | exact Nat.ne_of_gt (Nat.add_pos_left (by decide) _) | decide

theorem success (m : Nat → Nat) : result m = 0 ↔ m 12005 = 1 := by
  unfold result
  split
  · exact iff_of_true rfl ‹_›
  exact iff_of_false (nonzero _ _ _) ‹_›

/-- No write to the candidate buffer, name, proof jobs or evidence after
return from the proof service. The status store is the sole RAM change. -/
def Exit (q : Code) (s : St) (value : Nat) :=
  ∃ t, Run q s B.halt t [] ∧ t.mem = Isa.upd s.mem 75 value

private theorem halt (stored : s.mem 75 = v) : Exit B.halt s v := by
  refine ⟨s,.refl,?_⟩
  funext i
  rw [Isa.upd]; split
  · subst i; exact stored
  rfl

private theorem branch (hit : a.holds s = true) (left : HostPort.SafeExpr a.lhs s)
    (right : HostPort.SafeExpr a.rhs s) (next : Exit l.cursor s v) :
    Exit (.branch a l.bytes :: p) s v := by
  obtain ⟨t,path,eq⟩ := next
  exact ⟨_,Run.yes hit left right path,eq⟩

private theorem skip (miss : a.holds s = false) (left : HostPort.SafeExpr a.lhs s)
    (right : HostPort.SafeExpr a.rhs s) (next : Exit p s v) :
    Exit (.branch a l.bytes :: p) s v := by
  obtain ⟨t,path,eq⟩ := next
  exact ⟨_,Run.no miss left right path,eq⟩

private theorem slot (next : Exit p (store s 75 (e.eval s)) v) (safe : HostPort.SafeExpr e s := by trivial) :
    Exit (.scalar (.store (.lit 75) e) :: p) s v := by
  obtain ⟨t,path,eq⟩ := next
  refine ⟨_,Run.slot path (safe := safe),eq.trans ?_⟩
  change Isa.upd (Isa.upd _ _ _) _ _ = _
  funext i
  simp only [Isa.upd]; split <;> rfl

private theorem jump (s : St) (p : Code) : Exit (.jump Label.halt.bytes :: p) s (s.mem 75) :=
  ⟨s,Run.jump (l := .halt) Run.refl,by
    funext i
    rw [Isa.upd]; split
    · subst i; rfl
    rfl⟩

private theorem range (s : St) (old : s.mem 75 = 58) (cut base : Fin (2^64))
    (room : base.val + cut.val < 2^64) (tail : Code) :
    Exit (.branch ⟨.reg R.code,.gt,.lit cut⟩ Label.halt.bytes ::
      .scalar (.store (.lit 75) (.bin (.lit base) .add (.reg R.code))) ::
      .jump Label.halt.bytes :: tail) s (if s.regs R.code > cut.val then 58 else base.val + s.regs R.code) := by
  split
  · rename_i large
    exact branch (l := .halt) (decide_eq_true large) trivial trivial (halt old)
  rename_i small
  refine skip (l := .halt) (decide_eq_false small) trivial trivial (slot ?_ ⟨trivial,trivial,?_⟩)
  · exact jump _ _
  change base.val + s.regs R.code < 2^64
  omega

private theorem failed (s : St) : Exit B.failed s (if s.mem 12007 = 3 then 60 else 61) := by
  split
  · rename_i term
    refine slot (skip (l := .halt) (decide_eq_false ?_) ⟨trivial,of_decide_eq_true rfl⟩ trivial (slot (jump _ _)))
    exact fun h => h term
  rename_i other
  exact slot (branch (l := .halt) (decide_eq_true other) ⟨trivial,of_decide_eq_true rfl⟩ trivial (halt rfl))

private theorem parser (s : St) (old : s.mem 75 = 58) :
    Exit (B.after_487.drop 8) s (diagnostic (s.mem 12007) (s.regs R.code)) := by
  unfold diagnostic
  have rd : HostPort.SafeExpr (n := 23) (b := true) (.load (.lit 12007)) s :=
    ⟨trivial,of_decide_eq_true rfl⟩
  split
  · rename_i term
    exact branch (l := .term) (decide_eq_true term) rd trivial
      (range s old 4 39 (by decide) (.label Label.logic.bytes :: B.logic))
  rename_i other
  refine skip (l := .term) (decide_eq_false other) rd trivial ?_
  split
  · rename_i logic
    exact branch (l := .logic) (decide_eq_true logic) rd trivial
      (range s old 9 43 (by decide) (.label Label.failed.bytes :: B.failed))
  rename_i affine
  exact skip (l := .logic) (decide_eq_false affine) rd trivial
    (range s old 5 52 (by decide) (.label Label.term.bytes :: B.term))

private theorem read_code (next : Exit p (setReg s R.code (s.mem 12008)) v) :
    Exit (.scalar (.assign R.code (.load (.lit 12008))) :: p) s v := by
  obtain ⟨t,path,out⟩ := next
  exact ⟨t,Run.assign ⟨trivial,of_decide_eq_true rfl⟩ path,out⟩

private theorem parsing (s : St) (old : s.mem 75 = 58) (err : s.mem 12006 = 2) :
    Exit (B.after_487.drop 6) s (diagnostic (s.mem 12007) (s.mem 12008)) := by
  refine skip (l := .halt) (decide_eq_false (fun h => h err : ¬s.mem 12006 ≠ 2))
    ⟨trivial,of_decide_eq_true rfl⟩ trivial ?_
  let next := setReg s R.code (s.mem 12008)
  have code : next.regs R.code = s.mem 12008 := rfl
  have ready : Exit (B.after_487.drop 8) next (diagnostic (s.mem 12007) (s.mem 12008)) := by
    rw [← code]; exact parser next old
  exact read_code (p := B.after_487.drop 8) ready

private theorem remaining (s : St) (old : s.mem 75 = 58) (no : s.mem 12006 ≠ 1) :
    Exit (B.after_487.drop 4) s (failure (s.mem 12006) (s.mem 12007) (s.mem 12008)) := by
  have rd : HostPort.SafeExpr (n := 23) (b := true) (.load (.lit 12006)) s :=
    ⟨trivial,of_decide_eq_true rfl⟩
  rw [failure,ite_eq_right no]
  by_cases bad : s.mem 12006 = 3
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    exact branch (l := .halt) (decide_eq_true bad) rd trivial (halt old)
  refine skip (l := .halt) (decide_eq_false bad) rd trivial ?_
  split
  · rename_i negative
    exact branch (l := .failed) (decide_eq_true negative) rd trivial (failed s)
  rename_i other
  refine skip (l := .failed) (decide_eq_false other) rd trivial ?_
  split
  · exact parsing s old ‹_›
  exact branch (l := .halt) (decide_eq_true ‹s.mem 12006 ≠ 2›) rd trivial (halt old)

private theorem refuse (s : St) :
    Exit (B.after_487.drop 1) s (failure (s.mem 12006) (s.mem 12007) (s.mem 12008)) := by
  by_cases malformed : s.mem 12006 = 1
  · rw [failure,ite_eq_left malformed]
    exact slot (branch (l := .halt) (decide_eq_true malformed) ⟨trivial,of_decide_eq_true rfl⟩ trivial (halt rfl))
  exact slot (skip (l := .halt) (decide_eq_false malformed) ⟨trivial,of_decide_eq_true rfl⟩ trivial
    (slot (remaining (store (store s 75 39) 75 58) rfl malformed)))

theorem returned (s : St) : Exit B.after_487 s (result s.mem) := by
  unfold result
  split
  · rename_i accepted
    exact branch (l := .success) (decide_eq_true accepted) ⟨trivial,of_decide_eq_true rfl⟩ trivial
      ⟨_,Run.slot (Run.label Run.refl),rfl⟩
  exact skip (l := .success) (decide_eq_false ‹s.mem 12005 ≠ 1›) ⟨trivial,of_decide_eq_true rfl⟩ trivial (refuse s)

/-- Command, exact post-call branch and memory frame for an arbitrary
return. An earlier status in the caller cannot turn failure into success. -/
theorem run (s : St) (reply : Nat → Nat) :
    ∃ t, Run B.before_487 s B.halt t [⟨21,Isa.upd s.mem 9999 21,reply⟩] ∧
      t.mem = Isa.upd reply 75 (result reply) ∧ (t.mem 75 = 0 ↔ reply 12005 = 1) := by
  obtain ⟨t,path,eq⟩ := returned (serve s reply)
  exact ⟨t,Run.call reply path,eq,by rw [eq]; exact success reply⟩

end FormLang.Stage2.HostedCompile.Gate
