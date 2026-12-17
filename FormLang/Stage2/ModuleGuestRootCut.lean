import FormLang.Stage2.ModuleGuestRootWalk
import FormLang.Stage2.ModuleGuestLayout

/-! Recover the exact program interval from the root pass. No delimiter is
removed at the end of a raw program. Exactly one LF is removed before a
local suffix, except when there are no program rows. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {imp root : Cells} {src : Source}

/-- These are the only source facts needed by the root scan. The names,
rules and imported rows have no role in choosing or copying the program. -/
structure ProgramRows (imp root : Cells) (src : Source) : Prop where
  span : spanOK true imp root = true
  partition : rows root = src.body ++ src.locals.map Decl.line
  ordinaryRows : ∀ line ∈ src.body, ordinary line = true
  first : ∀ d ds, src.locals = d :: ds → declaration d.line = true

theorem ProgramRows.ofParsed (ok : Parsed true imp root src) : ProgramRows imp root src := by
  refine ⟨ok.span,ok.partition,ok.ordinaryRows,fun d ds h => ?_⟩
  exact (read_exact (ok.declared d (by simp [Source.decls,h]))).1

theorem ProgramRows.join (ok : ProgramRows imp root src) :
    [10].intercalate (src.body ++ src.locals.map Decl.line) = root := by
  rw [←ok.partition,rows_exact]

theorem ProgramRows.raw (ok : ProgramRows imp root src) (no : src.locals = []) : src.program = root := by
  simpa [Source.program,no] using ok.join

theorem ProgramRows.data (ok : ProgramRows imp root src) (input : RootInput imp root s) :
    At s.mem (s.regs R.line) ([10].intercalate (src.body ++ src.locals.map Decl.line) ++ [0]) := by
  rw [ok.join,input.line]; exact input.data

theorem ProgramRows.clean (ok : ProgramRows imp root src) : ∀ line ∈ src.body, Clean line :=
  fun line h => rows_clean (Bool.and_eq_true_iff.mp ok.span).2 line
    (by rw [ok.partition]; exact List.mem_append_left _ h)

theorem programOK_iff : src.programOK = true ↔
    (src.language ≠ 2 → SysChars src.program) ∧
    (src.program ≠ [] → src.language = 2 ∨ src.program.any opcode = true) := by
  simp only [Source.programOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,
    List.all_eq_true,SysChars]
  constructor
  · rintro ((named|nil)|⟨op,all⟩)
    · exact ⟨fun h => False.elim (h named),fun _ => .inl named⟩
    · exact ⟨by simp [nil],fun h => False.elim (h nil)⟩
    · exact ⟨fun _ => all,fun _ => .inr op⟩
  · rintro ⟨valid,seen⟩
    by_cases named : src.language = 2
    · exact .inl (.inl named)
    by_cases empty : src.program = []
    · exact .inl (.inr empty)
    exact .inr ⟨(seen empty).resolve_left named,valid named⟩

private structure Edge (pc : Cursor) (addr : Nat) (s t : St) : Prop where
  run : Run pc s B.program t
  stable : Stable s t
  linePtr : t.regs R.line = s.regs R.line
  kind : t.regs R.kind = s.regs R.kind
  mem : t.mem = s.mem
  cut : t.regs R.cut = addr

private theorem endEdge (mode : s.regs R.mode = 0) :
    ∃ t, Edge B.section_done (s.regs R.end) s t := by
  refine ⟨setReg s R.cut (s.regs R.end),?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,
    rfl,rfl,rfl,rfl⟩
  exact .no (decide_eq_false (show s.regs R.mode ≠ 1 by omega))
    (.no (decide_eq_false (show s.regs R.mode ≠ 2 by omega)) (.assign (.jump .refl)))

private theorem localEdge {d : Decl} {ds : List Decl} (mode : s.regs R.mode = 0)
    (decl : declaration d.line = true) (clean : Clean d.line)
    (data : At s.mem (s.regs R.line) (lines (d :: ds) ++ [0])) :
    ∃ t, Edge B.row (if s.regs R.line = s.regs R.root then s.regs R.line else s.regs R.line - 1) s t := by
  rw [lines,List.map_cons] at data
  obtain ⟨sep,sepOk,bytes⟩ := firstData data
  have ne : d.line ≠ [] := by intro nil; rw [nil] at decl; contradiction
  obtain ⟨u,r⟩ := row clean sepOk (.inl ne) bytes
  have run := r.run.trans (declared r decl).1
  have zero := r.stable.mode.trans mode
  let v := setReg u R.cut (u.regs R.line)
  rw [←r.linePtr,←r.stable.root]
  split
  · rename_i first
    exact ⟨v,run.trans (.no (decide_eq_false (not_not_intro zero))
      (.assign (.yes (decide_eq_true first) .refl))),
      r.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,r.linePtr,r.kind,r.mem,rfl⟩
  · rename_i later
    exact ⟨setReg v R.cut (u.regs R.line - 1),run.trans (.no (decide_eq_false (not_not_intro zero))
      (.assign (.no (decide_eq_false later) (.assign (.label .refl))))),
      r.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,r.linePtr,r.kind,r.mem,rfl⟩

private theorem delimiterCut {line : Nat} (ok : ProgramRows imp root src) (locals : src.locals ≠ [])
    (pos : line + (lines src.locals).length = rootBase imp + root.length) :
    (if line = rootBase imp then line else line - 1) = rootBase imp + src.program.length := by
  have eq := ok.join
  by_cases empty : src.body = []
  · have same : lines src.locals = root := by simpa [empty,lines] using eq
    rw [same] at pos
    have h : line = rootBase imp := by omega
    simp [h,Source.program,empty]
  · rw [join_append empty (by simp [locals])] at eq
    change src.program ++ 10 :: lines src.locals = root at eq
    rw [←eq,List.length_append,List.length_cons] at pos
    split <;> omega

private theorem chooseCut (ok : ProgramRows imp root src) (input : RootInput imp root s)
    (out : Walk src.body (src.locals.map Decl.line) src.language s t)
    (pos : t.regs R.line + (lines src.locals).length = rootBase imp + root.length) :
    ∃ u, Edge (if src.locals.map Decl.line = [] then B.section_done else B.row)
      (rootBase imp + src.program.length) t u := by
  have mode := out.stable.mode.trans input.mode
  have ptr := out.stable.root.trans input.rootPtr
  cases h : src.locals with
  | nil =>
    rw [ok.raw h,←input.stop,←out.stable.endPtr]
    exact endEdge mode
  | cons d ds =>
    have clean : Clean d.line := rows_clean (Bool.and_eq_true_iff.mp ok.span).2 _
      (by rw [ok.partition,h]; simp)
    have data : At t.mem (rootBase imp) (root ++ [0]) :=
      At_frame input.data fun a ha _ => out.stable.frame a (by unfold rootBase at ha; omega)
    obtain ⟨pre,parts⟩ : ∃ pre, root = pre ++ lines src.locals := by
      rw [←ok.join]; exact join_suffix _ _
    rw [parts,List.append_assoc] at data
    have point : rootBase imp + pre.length = t.regs R.line := by
      rw [parts,List.length_append] at pos; omega
    have suffix := (At_append.mp data).2
    rw [point,h] at suffix
    rw [← delimiterCut ok (by rw [h]; simp) pos,←ptr]
    exact localEdge mode (ok.first d ds h) clean suffix

structure CutAt (pc : Cursor) (imp root : Cells) (src : Source) (s t : St) : Prop where
  run : Run B.row s pc t
  stable : Stable s t
  linePtr : t.regs R.line = rootBase imp + root.length - (lines src.locals).length
  kind : t.regs R.kind = src.language
  cut : t.regs R.cut = rootBase imp + src.program.length
  seen : t.mem 5001 ≠ 0 ↔ src.language = 2 ∨ src.program.any opcode = true

abbrev Cut := CutAt B.copy_program

/-- Reach the program check even for whitespace-only Sys input. -/
theorem reachProgram (ok : ProgramRows imp root src) (input : RootInput imp root s)
    (valid : src.language ≠ 2 → SysChars src.program) : ∃ t, CutAt B.program imp root src s t := by
  have lang : select s (src.body.headD []) = src.language := by
    simp [select,input.line,input.rootPtr,input.kind,Source.language]
  obtain ⟨t,out⟩ := walk (ok.data input) ok.clean ok.ordinaryRows (by rw [input.line]; unfold rootBase; omega)
    (by rw [input.rootPtr,input.line]; exact Nat.le_refl _) input.mode (by rw [input.kind]; simp) lang valid
  have pos := out.linePtr
  rw [input.line,ok.join] at pos
  change t.regs R.line + (lines src.locals).length = rootBase imp + root.length at pos
  obtain ⟨u,edge⟩ := chooseCut ok input out pos
  refine ⟨u,out.run.trans edge.run,out.stable.trans edge.stable,by rw [edge.linePtr]; omega,
    edge.kind.trans out.kind,edge.cut,?_⟩
  rw [edge.mem,out.seen,input.seen]
  simp [Source.program]

theorem CutAt.accept (out : CutAt B.program imp root src s t) (input : RootInput imp root s)
    (good : src.programOK = true) : Cut imp root src s t := by
  refine ⟨out.run.trans ?_,out.stable,out.linePtr,out.kind,out.cut,out.seen⟩
  by_cases empty : t.regs R.cut = t.regs R.root
  · exact .yes (decide_eq_true empty) .refl
  have ne : src.program ≠ [] := by
    intro nil; apply empty; rw [out.cut,out.stable.root,input.rootPtr,nil]; rfl
  have flag := out.seen.mpr ((programOK_iff.mp good).2 ne)
  exact .no (decide_eq_false empty) (.no (decide_eq_false flag) (.label .refl))

theorem cut (ok : Parsed true imp root src) (input : RootInput imp root s) :
    ∃ t, Cut imp root src s t := by
  have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.valid).1).1
  obtain ⟨t,out⟩ := reachProgram (.ofParsed ok) input (programOK_iff.mp good).1
  exact ⟨t,out.accept input good⟩

end FormLang.Stage2.ModuleGuest.Root
