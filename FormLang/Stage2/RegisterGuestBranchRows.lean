import FormLang.Stage2.RegisterGuestLine
import FormLang.Stage2.RegisterGuestPassSlot

/-!
# The word-writing suffix of the register assembler's comparisons

The conditional's local skip is already an encoded instruction. The
last jump is deliberately *not* linked: it carries the interned name in
its second cell. The same jump block serves an unconditional `goto`.
-/
namespace FormLang.Stage2.RegisterGuest.Branch
open NamedControl (Cmd Cmp Form MarkedRow gate gate_rows)
open NamedParse (Bytes Names gotoKey)
open Isa SelfHost SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts us : MarkedRow} {x : Bytes} {m : Nat → Nat} {p : Nat}
  {s t u : St} {code more : List Nat}

/-- No metadata cells are excepted for any part of a scalar branch. -/
theorem unchanged (h : Emitted s t ts code []) (i : Nat) (stack : i < 5200 ∨ 5248 ≤ i)
    (away : i < s.regs R.pc ∨ t.regs R.pc ≤ i) : t.mem i = s.mem i :=
  h.same i stack away (by rw [h.cursor]; exact Nat.lt_or_ge _ _)

theorem append (a : Emitted s t ts code []) (b : Emitted t u us more [])
    (pc : 10000 ≤ s.regs R.pc) : Emitted s u (ts ++ us) (code ++ more) [] := by
  have mid := a.pc
  have last := b.pc
  refine ⟨?_, by rw [List.length_append]; omega, b.cursor.trans a.cursor,
    b.count.trans a.count, b.gap.trans a.gap, ?_, At_nil _ _, ?_⟩
  · rw [b.p,a.p,List.length_append]; omega
  · rw [At_append,← mid]
    refine ⟨At_frame a.rows ?_, b.rows⟩
    intro i lo hi
    exact unchanged b i (.inr (by omega)) (.inl (by omega))
  · intro i stack away _
    exact (unchanged b i stack (by omega)).trans (unchanged a i stack (by omega))

theorem above (h : Emitted s t ts code []) (room : t.regs R.pc < 75536)
    (i : Nat) (lo : 1500000 ≤ i) : t.mem i = s.mem i :=
  unchanged h i (.inr (by omega)) (.inr (by omega))

private def put (s : St) (a b c e : Nat) : St :=
  setReg (Pass.put4 s (s.regs R.pc) a b c e) R.pc (s.regs R.pc + 4)

private theorem put_emit (s : St) (a b c e : Nat) :
    Emitted s (put s a b c e) [] [a,b,c,e] [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, Pass.put4_at _ _ _ _ _ _, At_nil _ _,
    fun i _ away _ => Pass.put4_frame _ _ _ _ _ _ i away⟩

/-- Only the second token is read by `jump`. In a branch the first one
has a gap, in a standalone jump it does not. -/
theorem jump_run (g : Bool) (name : Cell d s.mem (s.regs R.p + 3) (.name x,true))
    (bound : 2000000 ≤ d x) : ∃ t, Run B.jump s B.next_line t ∧
      Emitted s t [(.name gotoKey,g),(.name x,true)] [7,d x,0,0] [] := by
  have high : 2000000 ≤ s.mem (s.regs R.p + 3) := name.name.1.symm ▸ bound
  have gap : s.mem (s.regs R.p + 3 + 1) ≠ 0 := by rw [name.gap]; exact Nat.one_ne_zero
  let r := setReg (setReg s R.p (s.regs R.p + 3)) R.name (s.mem (s.regs R.p + 3))
  let out := put r 7 (r.regs R.name) 0 0
  refine ⟨setReg out R.p (r.regs R.p + 3), ?_, ?_⟩
  · iterate 2 refine Run.assign ?_
    refine Run.no (decide_eq_false (Nat.not_lt.mpr high)) ?_
    refine Run.no (decide_eq_false gap) ?_
    iterate 4 refine Run.store ?_
    exact Run.assign (Run.assign (Run.jump (l := .next_line) Run.refl))
  · rw [← name.name.1]
    have row := put_emit r 7 (r.regs R.name) 0 0
    exact ⟨rfl, rfl, rfl, rfl, rfl, row.rows, At_nil _ _, row.same⟩

theorem jump_head (sym : Symbols d ns vs m) (tape : Tape d m p (ts ++ [lf]))
    (form : Form ns ts (.jump x)) :
    m p = d gotoKey ∧ m (p+1) = 0 ∧ m (p+3) ≠ 58 ∧ d x ≠ 0 := by
  change ts = [(.name gotoKey,false),(.name x,true)] at form
  subst ts
  have hit := tape.2.1.name
  have high := (sym.bounds _ hit.2).1
  exact ⟨tape.1.code, tape.1.gap, by rw [hit.1]; omega, hit.2⟩

/-- The jump reads both target cells before writing anything. Unlike a
branch, this block needs no separation premise for its own execution. -/
theorem jump (sym : Symbols d ns vs s.mem) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (form : Form ns ts (.jump x)) : ∃ t, Run B.jump s B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.cmd (Cmd.jump (n := ns.length) x))) [] := by
  change ts = [(.name gotoKey,false),(.name x,true)] at form
  subst ts
  exact jump_run false tape.2.1 (sym.bounds _ tape.2.1.name.2).1

private theorem gate_run (c : Cmp) (tag : s.regs R.cmp = c.tag) (pc : 10000 ≤ s.regs R.pc) :
    ∃ t, Run B.branch s B.jump t ∧ Emitted s t [] (assemble (gate c.invert (s.regs R.tmp))) [] := by
  let q := put s 6 (s.regs R.tmp) 0 2
  have row := put_emit s 6 (s.regs R.tmp) 0 2
  rw [gate_rows,Cmp.invert,← tag]
  by_cases skip : s.regs R.cmp < 160
  · rw [decide_eq_false (Nat.not_le.mpr skip)]
    refine ⟨q, ?_, row⟩
    iterate 4 refine Run.store ?_
    exact Run.assign (Run.yes (l := .jump) (decide_eq_true skip) Run.refl)
  · rw [decide_eq_true (Nat.le_of_not_lt skip)]
    refine ⟨_, ?_, append row (put_emit q 7 0 2 0) pc⟩
    iterate 4 refine Run.store ?_
    refine Run.assign (Run.no (decide_eq_false skip) ?_)
    iterate 4 refine Run.store ?_
    exact Run.assign (Run.label Run.refl)

/-- The extra subtraction and sum are eight stores with a single final
increment. The two successive `put`s describe the same final state. -/
private theorem equality_run (small : s.regs R.tmp < 26) (pc : 10000 ≤ s.regs R.pc) :
    ∃ t, Run B.equality s B.branch t ∧
      Emitted s t [] [2,s.regs R.tmp+1,s.regs R.left,s.regs R.target,
        1,s.regs R.tmp,s.regs R.tmp,s.regs R.tmp+1] [] ∧
      t.regs R.cmp = s.regs R.cmp ∧ t.regs R.tmp = s.regs R.tmp := by
  let k := s.regs R.tmp
  let q := put s 2 (k+1) (s.regs R.left) (s.regs R.target)
  let first := Pass.put4 s (s.regs R.pc) 2 (k+1) (s.regs R.left) (s.regs R.target)
  let out := setReg (Pass.put4 first (s.regs R.pc + 4) 1 k k (k+1)) R.pc (s.regs R.pc + 8)
  have row := put_emit s 2 (k+1) (s.regs R.left) (s.regs R.target)
  have both := append row (put_emit q 1 k k (k+1)) pc
  refine ⟨out, ?_, ⟨rfl,rfl,rfl,rfl,rfl,both.rows,At_nil _ _,both.same⟩, rfl, rfl⟩
  refine Run.no (decide_eq_false (Nat.not_le.mpr small)) ?_
  iterate 8 refine Run.store ?_
  exact Run.assign (Run.label Run.refl)

private def diff (c : Cmp) (s : St) : List Nat :=
  let k := s.regs R.tmp
  let x := s.regs R.target
  let y := s.regs R.left
  [2,k,x,y] ++ if c.both then [2,k+1,y,x,1,k,k,k+1] else []

private theorem subtract_run (c : Cmp) (tag : s.regs R.cmp = c.tag)
    (small : c.both = true → s.regs R.tmp < 26) (pc : 10000 ≤ s.regs R.pc) :
    ∃ t, Run B.subtract s B.branch t ∧ Emitted s t [] (diff c s) [] ∧
      t.regs R.cmp = s.regs R.cmp ∧ t.regs R.tmp = s.regs R.tmp := by
  let q := put s 2 (s.regs R.tmp) (s.regs R.target) (s.regs R.left)
  have row := put_emit s 2 (s.regs R.tmp) (s.regs R.target) (s.regs R.left)
  have iff : c.both = true ↔ s.regs R.cmp = 133 ∨ s.regs R.cmp = 161 := by
    simp only [Cmp.both,Bool.or_eq_true,beq_iff_eq,tag]
  dsimp only [diff]
  by_cases pair : c.both = true
  · rw [ite_eq_left pair]
    have mid : 10000 ≤ q.regs R.pc := Nat.le_trans pc (Nat.le_add_right _ 4)
    obtain ⟨t,run,out,cmp,tmp⟩ := equality_run (s := q) (small pair) mid
    refine ⟨t, ?_, append row out pc, cmp, tmp⟩
    iterate 4 refine Run.store ?_
    refine Run.assign ?_
    rcases iff.mp pair with ne | eq
    · exact Run.yes (l := .equality) (decide_eq_true ne) run
    · have miss : s.regs R.cmp ≠ 133 := by omega
      exact Run.no (decide_eq_false miss)
        (Run.no (decide_eq_false (not_not_intro eq)) (Run.label run))
  · rw [ite_eq_right pair]
    have miss : s.regs R.cmp ≠ 133 := fun h => pair (iff.mpr (.inl h))
    have neq : s.regs R.cmp ≠ 161 := fun h => pair (iff.mpr (.inr h))
    refine ⟨q, ?_, row, rfl, rfl⟩
    iterate 4 refine Run.store ?_
    exact Run.assign (Run.no (decide_eq_false miss)
      (Run.yes (l := .branch) (decide_eq_true neq) Run.refl))

private def swap (s : St) : St :=
  setReg (setReg (setReg s R.item (s.regs R.target)) R.target (s.regs R.left))
    R.left (s.regs R.target)

private def ordered (c : Cmp) (s : St) : St :=
  if c.tag = 60 ∨ c.tag = 162 then swap s else s

private theorem order_run (c : Cmp) (tag : s.regs R.cmp = c.tag)
    (key : s.mem (s.regs R.p) = s.mem 1500006) (gap : s.mem (s.regs R.p + 1) ≠ 0)
    (small : s.regs R.tmp < 27) : Run B.test s B.subtract (ordered c s) := by
  have swapped : Run B.swap s B.subtract (swap s) :=
    Run.assign (Run.assign (Run.assign (Run.label Run.refl)))
  refine Run.no (decide_eq_false (not_not_intro key)) ?_
  refine Run.no (decide_eq_false gap) ?_
  refine Run.no (decide_eq_false (Nat.not_le.mpr small)) ?_
  rw [ordered,← tag]
  by_cases lt : s.regs R.cmp = 60
  · rw [ite_eq_left (Or.inl lt)]
    exact Run.yes (l := .swap) (decide_eq_true lt) swapped
  refine Run.no (decide_eq_false lt) ?_
  by_cases ge : s.regs R.cmp = 162
  · rw [ite_eq_left (Or.inr ge)]
    exact Run.no (decide_eq_false (not_not_intro ge)) (Run.label swapped)
  · rw [ite_eq_right (not_or_intro lt ge)]
    exact Run.yes (l := .subtract) (decide_eq_true ge) Run.refl

private theorem ordered_frame (c : Cmp) (s : St) :
    Emitted s (ordered c s) [] [] [] ∧ (ordered c s).regs R.cmp = s.regs R.cmp ∧
    (ordered c s).regs R.tmp = s.regs R.tmp := by
  unfold ordered
  split <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,At_nil _ _,At_nil _ _,fun _ _ _ _ => rfl⟩,rfl,rfl⟩

private theorem diff_calc (c : Cmp) (s : St) : diff c (ordered c s) =
    assemble ((c.calc (s.regs R.tmp) (s.regs R.target) (s.regs R.left)).map Instr.basic) := by
  cases c <;> rfl

/-- The comparison stage does not consume the `goto` token. It has to
survive *all* arithmetic stores, as does the following name. -/
theorem test_run (c : Cmp) (tag : s.regs R.cmp = c.tag)
    (key : s.mem (s.regs R.p) = s.mem 1500006) (gap : s.mem (s.regs R.p + 1) ≠ 0)
    (small : s.regs R.tmp < 27) (pair : c.both = true → s.regs R.tmp < 26)
    (pc : 10000 ≤ s.regs R.pc) : ∃ t, Run B.test s B.jump t ∧ Emitted s t []
      (assemble ((c.calc (s.regs R.tmp) (s.regs R.target) (s.regs R.left)).map Instr.basic) ++
        assemble (gate c.invert (s.regs R.tmp))) [] := by
  have run := order_run c tag key gap small
  obtain ⟨frame,cmp,tmp⟩ := ordered_frame c s
  have low : 10000 ≤ (ordered c s).regs R.pc := by rw [frame.pc]; exact pc
  obtain ⟨t,sub,rows,cmp',tmp'⟩ := subtract_run c (cmp.trans tag) (by rw [tmp]; exact pair) low
  have mid : 10000 ≤ t.regs R.pc := by rw [rows.pc]; exact Nat.le_trans low (Nat.le_add_right _ _)
  obtain ⟨u,gate,final⟩ := gate_run c (cmp'.trans (cmp.trans tag)) mid
  rw [tmp',tmp] at final
  rw [diff_calc] at rows
  exact ⟨u,run.trans (sub.trans gate),append frame (append rows final low) pc⟩

end FormLang.Stage2.RegisterGuest.Branch
