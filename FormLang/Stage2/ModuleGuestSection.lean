import FormLang.Stage2.ModuleGuestRow

/-! Induction on a physical section. `Scoped` is consumed in lockstep
with the actual rows, both across each LF and on the final NUL edge.
An empty section takes the direct exit at `row`. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure SectionData (ds : List Decl) (s : St) : Prop where
  low : 8500000 ≤ s.regs R.line
  high : s.regs R.line + (lines ds).length ≤ 9286433
  data : At s.mem (s.regs R.line) (lines ds ++ [0])
  mode : s.regs R.mode ≠ 0
  imports : s.regs R.mode = 1 → ∀ d ∈ ds, d.rule = .term ∧ 64 ∉ d.line

structure SectionDone (trie : TrieAPI) (p : Plan) (remaining : List Decl) (s t : St) : Prop where
  run : Run B.row s B.section_done t
  mode : t.regs R.mode = s.regs R.mode
  frame : RowFrame s t
  rest : ∃ xs ys, p.assigned = xs ++ ys ∧ Stage trie p.source xs t ∧
    Scoped (previous xs) remaining ys

variable {trie : TrieAPI} {s t u : St} {p : Plan} {src : Source} {imp root : Cells}
  {xs ys : List Bound} {x : Bound} {ds rest : List Decl} {d : Decl}

private theorem more_lines (d : Decl) (ds : List Decl) (ne : ds ≠ []) :
    lines (d :: ds) ++ [0] = d.line ++ 10 :: (lines ds ++ [0]) := by
  unfold lines
  rw [List.map_cons,List.intercalate_cons_of_ne_nil (by simp [ne])]
  simp [List.append_assoc]

private theorem head_data (info : SectionData (d :: ds) s) : LineAt d s := by
  have data := info.data; have hi := info.high
  by_cases nil : ds = []
  · subst ds
    exact ⟨info.mode,info.low,by simpa [lines] using hi,0,.inr rfl,by simpa [lines] using data⟩
  rw [more_lines d ds nil] at data
  have len := congrArg List.length (more_lines d ds nil)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  obtain ⟨atLine,tail⟩ := At_append.mp data
  exact ⟨info.mode,info.low,by omega,10,.inl rfl,
    At_append.mpr ⟨atLine,At_cons.mpr ⟨(At_cons.mp tail).1,At_nil _ _⟩⟩⟩

private theorem carry_char (done : Processed trie src xs x s t) {sep : Nat} {tail : Cells}
    (data : At s.mem (s.regs R.line) (x.decl.line ++ sep :: tail)) (lo : 8500000 ≤ s.regs R.line) :
    t.mem (t.regs R.stop) = sep ∧ At t.mem (t.regs R.stop + 1) tail := by
  rw [done.stop]
  exact At_cons.mp (At_frame (At_append.mp data).2 (fun _ h _ => done.frame.high done.stage (by omega)))

theorem Processed.last (done : Processed trie src xs x s t)
    (data : At s.mem (s.regs R.line) (x.decl.line ++ [0])) (lo : 8500000 ≤ s.regs R.line) :
    ∃ u, Run B.row s B.section_done u ∧ Stage trie src (xs ++ [x]) u ∧
      u.regs R.mode = s.regs R.mode ∧ RowFrame s u := by
  have ch := (carry_char done data lo).1
  let u := setReg t R.line (t.regs R.stop)
  have step : Run B.next t B.section_done u := .assign (.yes (decide_eq_true ch) .refl)
  exact ⟨u,done.run.trans step,done.stage.move rfl rfl rfl rfl rfl,done.mode,
    done.frame.trans (.same rfl rfl rfl (fun _ _ => rfl))⟩

theorem Processed.more (done : Processed trie src xs x s t) {rest : Cells}
    (data : At s.mem (s.regs R.line) (x.decl.line ++ 10 :: rest)) (lo : 8500000 ≤ s.regs R.line) :
    ∃ u, Run B.row s B.row u ∧ Stage trie src (xs ++ [x]) u ∧
      u.regs R.mode = s.regs R.mode ∧ RowFrame s u ∧
      u.regs R.line = s.regs R.line + x.decl.line.length + 1 ∧ At u.mem (u.regs R.line) rest := by
  obtain ⟨ch,tail⟩ := carry_char done data lo
  let u := setReg (setReg t R.line (t.regs R.stop)) R.line (t.regs R.stop + 1)
  have miss : t.mem (t.regs R.stop) ≠ 0 := by rw [ch]; decide
  have step : Run B.next t B.row u := .assign (.no (decide_eq_false miss) (.assign (.jump .refl)))
  exact ⟨u,done.run.trans step,done.stage.move rfl rfl rfl rfl rfl,done.mode,
    done.frame.trans (.same rfl rfl rfl (fun _ _ => rfl)),congrArg (· + 1) done.stop,tail⟩

private theorem next (info : SectionData (x.decl :: ds) s) (done : Processed trie src xs x s t)
    (ne : ds ≠ []) :
    ∃ u, Run B.row s B.row u ∧ Stage trie src (xs ++ [x]) u ∧ SectionData ds u ∧
      u.regs R.mode = s.regs R.mode ∧ RowFrame s u := by
  have data := info.data
  rw [more_lines _ _ ne] at data
  obtain ⟨u,run,stage,mode,frame,line,tail⟩ := done.more data info.low
  have len := congrArg List.length (more_lines x.decl ds ne)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  have hi := info.high; have lo := info.low
  exact ⟨u,run,stage,⟨by omega,by omega,tail,fun eq => info.mode (mode.symm.trans eq),
    fun eq d h => info.imports (mode.symm.trans eq) d (.tail _ h)⟩,mode,frame⟩

theorem section_run (r : RootAPI) (rules : RuleAPI) (api : LogicAPI trie)
    (ok : Planned true imp root p) (pos : p.assigned = xs ++ ys)
    (start : Stage trie p.source xs s) (info : SectionData ds s)
    (scope : Scoped (previous xs) (ds ++ rest) ys) : ∃ t, SectionDone trie p rest s t := by
  induction ds generalizing xs ys s with
  | nil =>
    have nul : s.mem (s.regs R.line) = 0 := (At_cons.mp (show At s.mem _ [0] from info.data)).1
    exact ⟨s,.yes (decide_eq_true nul) .refl,rfl,.same rfl rfl rfl (fun _ _ => rfl),
      xs,ys,pos,start,scope⟩
  | cons d ds ih =>
    rw [List.cons_append] at scope
    cases scope with
    | @cons _ _ _ gs tail hd tl =>
      let x := Bound.mk d gs
      have spec : RowSpec p.source xs x := row_spec (ys := tail) ok pos hd
      obtain ⟨t,done⟩ := process r rules api start spec (head_data info)
        (fun h => info.imports h d (.head _))
      have pos' : p.assigned = (xs ++ [x]) ++ tail := by rw [pos,List.append_assoc]; rfl
      have nextScope : Scoped (previous (xs ++ [x])) (ds ++ rest) tail := by
        rw [previous_snoc]; exact tl
      by_cases empty : ds = []
      · subst ds
        obtain ⟨u,path,stage,mode,frame⟩ := done.last (by simpa [lines] using info.data) info.low
        exact ⟨u,path,mode,frame,_,_,pos',stage,nextScope⟩
      obtain ⟨u,path,stage,more,mode,frame⟩ := next info done empty
      obtain ⟨v,out⟩ := ih pos' stage more nextScope
      exact ⟨v,path.trans out.run,out.mode.trans mode,frame.trans out.frame,out.rest⟩

end FormLang.Stage2.ModuleGuest
