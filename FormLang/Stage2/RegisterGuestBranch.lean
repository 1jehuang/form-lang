import FormLang.Stage2.RegisterGuestBranchCompare

/-!
# Accepted jumps and branches in the running register assembler

`condition` starts on the `if` token, after dispatch. Both operands run
through the supplied `ExprOperand` cut. The comparison grammar provides
their lookahead, while `Test.ok` and the line's static width supply their
resource bounds. The resulting RAM is still the *first* pass, before any
symbolic jump has been linked. See also `Branch.jump` for a plain `goto`.
-/
namespace FormLang.Stage2.RegisterGuest.Branch
open NamedControl (Cmd Test Form MarkedRow gap erase gate)
open NamedParse (Names Bytes expression gotoKey ifKey)
open Isa SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts us xs ys : MarkedRow} {a : Test ns.length} {x : Bytes}
  {s t : St} {g : Bool} {code : List Nat}

private def basic (bs : List Basic) := assemble (bs.map Instr.basic)

private def tests {n : Nat} (a : Test n) := basic a.arith ++ assemble (gate a.cmp.invert a.tmp)

private theorem words (d : Dict) (a : Test ns.length) (x : Bytes) :
    Wire.words d (Wire.cmd (.branch a x)) = basic a.left.code ++
      (basic a.right.code ++ (tests a ++ [7,d x,0,0])) := by
  rw [Wire.words_cmd]
  change assemble a.fixed ++ [7,d x,0,0] = _
  simp only [Test.fixed,Test.operands,List.map_append,tests,basic,assemble,
    List.flatMap_append,List.append_assoc]

private theorem basic_length (bs : List Basic) : (basic bs).length = 4*bs.length := by
  rw [basic,assemble_length,List.length_map]

private theorem operand_frame {bs : List Basic} (h : ExprPost s t ts bs) :
    Emitted s t ts (basic bs) [] := by
  refine ⟨h.p, ?_, h.cursor, h.count, h.gap, h.code, At_nil _ _,
    fun i stack away _ => h.same i stack away⟩
  rw [basic_length]; exact h.pc

/-- Carry only the unconsumed tape across the operand or comparison
stores. No upper bound on the metadata pointer is needed. -/
private theorem advance (out : Emitted s t ts code []) (sym : Symbols d ns vs s.mem)
    (keys : Keys d s.mem) (rest : Tape d s.mem (s.regs R.p + 3*ts.length) us)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) (room : t.regs R.pc < 75536) :
    Symbols d ns vs t.mem ∧ Keys d t.mem ∧ Tape d t.mem (t.regs R.p) us ∧
      1500000 ≤ t.regs R.p ∧ 10000 ≤ t.regs R.pc := by
  have high := above out room
  refine ⟨sym.frame (fun i h _ => high i (by omega)),
    keys.transport (.refl _) (fun i h _ => high i h), ?_, ?_, ?_⟩
  · rw [out.p]; exact rest.frame fun i h _ => high i (by omega)
  · rw [out.p]; exact Nat.le_trans lo (Nat.le_add_right _ _)
  · rw [out.pc]; exact Nat.le_trans pc (Nat.le_add_right _ _)

private theorem left_run (operand : ExprOperand) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) ((.name ifKey,false) :: xs))
    (cmp : Tape d s.mem (s.regs R.p + 3*((.name ifKey,false) :: xs).length) (a.cmp.spelling g))
    (space : gap xs = true) (spell : erase xs = expression ns a.lhs)
    (base : s.regs R.tmp = ns.length) (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + (basic a.left.code).length < 75536) (ok : a.left.ok = true) :
    ∃ t, Run B.condition s B.comparison t ∧
      Emitted s t ((.name ifKey,false) :: xs) (basic a.left.code) [] ∧
      t.regs R.left = a.left.src ∧ t.regs R.tmp = a.left.next := by
  let q := setReg (setReg s R.mode 3) R.p (s.regs R.p + 3)
  have start : Run B.condition s B.expression q := by
    refine Run.assign (Run.assign (Run.no (decide_eq_false (first_gap tape.2 space)) ?_))
    exact Run.jump (l := .expression) Run.refl
  have head : Emitted s q [(.name ifKey,false)] [] [] :=
    ⟨rfl,rfl,rfl,rfl,rfl,At_nil _ _,At_nil _ _,fun _ _ _ _ => rfl⟩
  rw [List.length_cons,
    show s.regs R.p + 3*(xs.length+1) = s.regs R.p + 3 + 3*xs.length by omega] at cmp
  rw [basic_length] at room
  obtain ⟨t,run,out,src,tmp⟩ := operand (s := q) a.lhs ns.length 3 sym tape.2 spell
    (Nat.le_trans lo (Nat.le_add_right _ 3)) pc room base rfl (by decide) (cmp_stop cmp) ok
  exact ⟨t,start.trans run,append head (operand_frame out) pc,src,tmp⟩

private theorem right_run (operand : ExprOperand) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) ((a.cmp.spelling g ++ ys) ++ ending x))
    (spell : erase ys = expression ns a.rhs) (base : s.regs R.tmp = a.left.next)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + (basic a.right.code).length < 75536) (ok : a.right.ok = true) :
    ∃ t, Run B.comparison s B.test t ∧
      Emitted s t (a.cmp.spelling g ++ ys) (basic a.right.code) [] ∧
      t.regs R.target = s.regs R.left ∧ t.regs R.cmp = a.cmp.tag ∧
      t.regs R.left = a.right.src ∧ t.regs R.tmp = a.tmp := by
  rw [List.append_assoc] at tape
  obtain ⟨cmp,rest⟩ := Tape.append_iff.mp tape
  obtain ⟨rhs,tail⟩ := Tape.append_iff.mp rest
  obtain ⟨q,start,head,mem,target,tag,tmp,mode⟩ := comparison cmp (expr_head sym rhs spell).2
  have sym' : Symbols d ns vs q.mem := mem.symm ▸ sym
  have rhs' : Tape d q.mem (q.regs R.p) ys := by rw [mem,head.p]; exact rhs
  have stop : q.mem (q.regs R.p + 3*ys.length) ≠ 43 ∧ q.mem (q.regs R.p + 3*ys.length) ≠ 45 := by
    have high := (sym.bounds gotoKey tail.1.name.2).1
    rw [mem,head.p,tail.1.name.1]; omega
  have low : 1500000 ≤ q.regs R.p := by rw [head.p]; exact Nat.le_trans lo (Nat.le_add_right _ _)
  have pc' : q.regs R.pc = s.regs R.pc := head.pc
  rw [basic_length,← pc'] at room
  obtain ⟨t,run,out,src,next⟩ := operand (s := q) a.rhs a.left.next 4 sym' rhs' spell low
    (pc'.symm ▸ pc) room (tmp.trans base) mode (by decide) stop ok
  exact ⟨t,start.trans run,append head (operand_frame out) pc,out.target.trans target,
    out.cmp.trans tag,src,next⟩

private theorem finish (sym : Symbols d ns vs s.mem) (keys : Keys d s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ending x)) (lo : 1500000 ≤ s.regs R.p)
    (pc : 10000 ≤ s.regs R.pc) (room : s.regs R.pc + (tests a).length < 75536)
    (target : s.regs R.target = a.left.src) (cmp : s.regs R.cmp = a.cmp.tag)
    (src : s.regs R.left = a.right.src) (tmp : s.regs R.tmp = a.tmp)
    (small : a.tmp < 27) (pair : a.cmp.both = true → a.tmp < 26) :
    ∃ t, Run B.test s B.next_line t ∧ Emitted s t (ending x) (tests a ++ [7,d x,0,0]) [] := by
  have key := tape.1.name.1.trans keys.gotoKey.symm
  have space : s.mem (s.regs R.p + 1) ≠ 0 := by rw [tape.1.gap]; exact Nat.one_ne_zero
  obtain ⟨u,run,out⟩ := test_run a.cmp cmp key space (tmp.symm ▸ small) (by rw [tmp]; exact pair) pc
  rw [tmp,target,src] at out
  change Emitted s u [] (tests a) [] at out
  obtain ⟨sym',_,tail,_,_⟩ := advance out sym keys tape lo pc (by rw [out.pc]; exact room)
  obtain ⟨t,jump,rows⟩ := jump_run (s := u) true tail.2.1 (sym'.bounds _ tail.2.1.name.2).1
  exact ⟨t,run.trans jump,append out rows pc⟩

/-- Accepted `if` commands, from the target of dispatch to the start of
`next_line` on the unconsumed LF. The final width guard includes the
symbolic jump and, where present, the inverted comparison's skip row. -/
theorem condition (operand : ExprOperand) (sym : Symbols d ns vs s.mem) (keys : Keys d s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns ts (.branch a x))
    (base : s.regs R.tmp = ns.length) (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + 4*(Cmd.branch a x).width < 75536) (ok : a.ok = true) :
    ∃ t, Run B.condition s B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.cmd (.branch a x))) [] := by
  obtain ⟨xs,ys,g,eq,space,left,right⟩ := spelling form
  have split : ts = ((.name ifKey,false) :: xs) ++ ((a.cmp.spelling g ++ ys) ++ ending x) := by
    rw [eq]; simp only [List.cons_append,List.append_assoc]
  rw [split] at tape ⊢
  rw [← Wire.length_cmd,← Wire.length_words d,words,List.length_append,List.length_append,
    List.length_append] at room
  rw [words]
  simp only [Test.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨l,r⟩,small⟩,both⟩ := ok
  obtain ⟨front,rest⟩ := Tape.append_iff.mp (Tape.append_iff.mp tape).1
  have cmp := (Tape.append_iff.mp (Tape.append_iff.mp rest).1).1
  obtain ⟨u,first,out,src,tmp⟩ := left_run operand sym front cmp space left base lo pc (by omega) l
  have mid := out.pc
  obtain ⟨sym',keys',rest',lo',pc'⟩ := advance out sym keys rest lo pc (by omega)
  obtain ⟨v,second,rows,target,tag,rhs,next⟩ :=
    right_run operand sym' rest' right tmp lo' pc' (by omega) r
  have last := rows.pc
  obtain ⟨sym'',keys'',endTape,lo'',pc''⟩ :=
    advance rows sym' keys' (Tape.append_iff.mp rest').2 lo' pc' (by omega)
  have pair (h : a.cmp.both = true) : a.tmp < 26 := by simpa [h] using both
  obtain ⟨t,done,final⟩ :=
    finish sym'' keys'' endTape lo'' pc'' (by omega) (target.trans src) tag rhs next small pair
  exact ⟨t,first.trans (second.trans done),append out (append rows final pc') pc⟩

end FormLang.Stage2.RegisterGuest.Branch
