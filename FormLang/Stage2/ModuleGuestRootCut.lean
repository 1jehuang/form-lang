import FormLang.Stage2.ModuleGuestRootWalk
import FormLang.Stage2.ModuleGuestLayout

/-! Recover the exact program interval from the root pass. No delimiter is
removed at the end of a raw program. Exactly one LF is removed before a
local suffix, except when there are no program rows. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {imp root : Cells} {src : Source}

private theorem sourceWalk (ok : Parsed true imp root src) (input : RootInput imp root s) :
    ∃ t, Walk src.body (src.locals.map Decl.line) src.language s t ∧
      (src.program ≠ [] → t.mem 5001 ≠ 0) := by
  have eq : [10].intercalate (src.body ++ src.locals.map Decl.line) = root :=
    congrArg Prod.snd ok.exact
  have data : At s.mem (s.regs R.line)
      ([10].intercalate (src.body ++ src.locals.map Decl.line) ++ [0]) := by
    rw [eq,input.line]; exact input.data
  have clean : ∀ line ∈ src.body, Clean line := fun line h =>
    rows_clean (Bool.and_eq_true_iff.mp ok.span).2 line
      (by rw [ok.partition]; exact List.mem_append_left _ h)
  have lang : select s (src.body.headD []) = src.language := by
    simp [select,input.line,input.rootPtr,input.kind,Source.language]
  have good := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.valid).1).1
  simp only [Source.programOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at good
  have valid : src.language ≠ 2 → SysChars src.program := by
    intro diff
    rcases good with (named|nil)|⟨_,all⟩
    · contradiction
    · simp [nil,SysChars]
    · exact fun c h => Bool.or_eq_true_iff.mp (List.all_eq_true.mp all c h)
  obtain ⟨t,out⟩ := walk data clean ok.ordinaryRows (by rw [input.line]; unfold rootBase; omega)
    (by rw [input.rootPtr,input.line]; exact Nat.le_refl _) input.mode (by rw [input.kind]; simp) lang valid
  refine ⟨t,out,fun ne => out.seen.mpr (.inr ?_)⟩
  rcases good with (named|nil)|⟨op,_⟩
  · exact .inl named
  · contradiction
  · exact .inr op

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
    (rd : read d.line = some d) (clean : Clean d.line)
    (data : At s.mem (s.regs R.line) (lines (d :: ds) ++ [0])) :
    ∃ t, Edge B.row (if s.regs R.line = s.regs R.root then s.regs R.line else s.regs R.line - 1) s t := by
  have head : ∃ sep, (sep = 10 ∨ sep = 0) ∧ At s.mem (s.regs R.line) (d.line ++ [sep]) := by
    cases ds with
    | nil => exact ⟨0,.inr rfl,by simpa [lines] using data⟩
    | cons e ds =>
      simp only [lines,List.map_cons,List.intercalate_cons_cons,List.append_assoc,
        List.cons_append] at data
      obtain ⟨bytes,suffix⟩ := At_append.mp data
      exact ⟨10,.inl rfl,At_append.mpr ⟨bytes,At_cons.mpr ⟨(At_cons.mp suffix).1,At_nil _ _⟩⟩⟩
  obtain ⟨sep,sepOk,bytes⟩ := head
  obtain ⟨u,r,run,_⟩ := declRow rd clean sepOk bytes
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

private theorem delimiterCut {line : Nat} (ok : Parsed true imp root src) (locals : src.locals ≠ [])
    (pos : line + (lines src.locals).length = rootBase imp + root.length) :
    (if line = rootBase imp then line else line - 1) = rootBase imp + src.program.length := by
  have eq : [10].intercalate (src.body ++ src.locals.map Decl.line) = root :=
    congrArg Prod.snd ok.exact
  by_cases empty : src.body = []
  · have same : lines src.locals = root := by simpa [empty,lines] using eq
    rw [same] at pos
    have h : line = rootBase imp := by omega
    simp [h,Source.program,empty]
  · rw [join_append empty (by simp [locals])] at eq
    change src.program ++ 10 :: lines src.locals = root at eq
    rw [←eq,List.length_append,List.length_cons] at pos
    split <;> omega

private theorem chooseCut (ok : Parsed true imp root src) (input : RootInput imp root s)
    (out : Walk src.body (src.locals.map Decl.line) src.language s t)
    (pos : t.regs R.line + (lines src.locals).length = rootBase imp + root.length) :
    ∃ u, Edge (if src.locals.map Decl.line = [] then B.section_done else B.row)
      (rootBase imp + src.program.length) t u := by
  have mode := out.stable.mode.trans input.mode
  have ptr := out.stable.root.trans input.rootPtr
  cases h : src.locals with
  | nil =>
    rw [ok.no_proofs h,←input.stop,←out.stable.endPtr]
    exact endEdge mode
  | cons d ds =>
    have mem : d ∈ src.decls := by simp [Source.decls,h]
    have data : At t.mem (rootBase imp) (root ++ [0]) :=
      At_frame input.data fun a ha _ => out.stable.frame a (by unfold rootBase at ha; omega)
    have suffix := local_data ok data
    rw [show rootBase imp + root.length - (lines src.locals).length = t.regs R.line by omega,h] at suffix
    rw [← delimiterCut ok (by rw [h]; simp) pos,←ptr]
    exact localEdge mode (ok.declared d mem) (declared_clean ok mem) suffix

structure Cut (imp root : Cells) (src : Source) (s t : St) : Prop where
  run : Run B.row s B.copy_program t
  stable : Stable s t
  linePtr : t.regs R.line = rootBase imp + root.length - (lines src.locals).length
  kind : t.regs R.kind = src.language
  cut : t.regs R.cut = rootBase imp + src.program.length

theorem cut (ok : Parsed true imp root src) (input : RootInput imp root s) :
    ∃ t, Cut imp root src s t := by
  obtain ⟨t,out,seen⟩ := sourceWalk ok input
  have pos := out.linePtr
  rw [input.line,show [10].intercalate (src.body ++ src.locals.map Decl.line) = root from
    congrArg Prod.snd ok.exact] at pos
  change t.regs R.line + (lines src.locals).length = rootBase imp + root.length at pos
  obtain ⟨u,edge⟩ := chooseCut ok input out pos
  have frame := out.stable.trans edge.stable
  have path : Run B.program u B.copy_program u := by
    by_cases empty : u.regs R.cut = u.regs R.root
    · exact .yes (decide_eq_true empty) .refl
    have ne : src.program ≠ [] := by
      intro nil; apply empty; rw [edge.cut,frame.root,input.rootPtr,nil]; rfl
    have flag : u.mem 5001 ≠ 0 := by rw [edge.mem]; exact seen ne
    exact .no (decide_eq_false empty) (.no (decide_eq_false flag) (.label .refl))
  exact ⟨u,out.run.trans (edge.run.trans path),frame,by rw [edge.linePtr]; omega,
    edge.kind.trans out.kind,edge.cut⟩

end FormLang.Stage2.ModuleGuest.Root
