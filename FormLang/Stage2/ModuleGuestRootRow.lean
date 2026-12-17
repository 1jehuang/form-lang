import FormLang.Stage2.ModuleGuestRootKeyword

/-! `row` and `scan` stop on either LF or NUL. The first keyword tests
are shared by the root pass and both declaration passes. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {line : Cells} {sep : Nat} {d : Decl}

def Clean (line : Cells) := ∀ c ∈ line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127

private theorem scan (ok : Clean line) (endCh : sep = 10 ∨ sep = 0)
    (data : At s.mem (s.regs R.stop) (line ++ [sep])) :
    ∃ t, Run B.scan s B.first t ∧ t.mem = s.mem ∧
      t.regs R.stop = s.regs R.stop + line.length ∧ ∀ i, i ≠ R.stop → t.regs i = s.regs i := by
  induction line generalizing s with
  | nil =>
    have hd := (At_cons.mp data).1
    refine ⟨s,?_,rfl,rfl,fun _ _ => rfl⟩
    rcases endCh with rfl|rfl
    · exact .no (decide_eq_false (show s.mem (s.regs R.stop) ≠ 0 by omega))
        (.yes (decide_eq_true hd) .refl)
    · exact .yes (decide_eq_true hd) .refl
  | cons c line ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    obtain ⟨⟨nz,nl,_⟩,more⟩ := List.forall_mem_cons.mp ok
    let u := setReg s R.stop (s.regs R.stop + 1)
    obtain ⟨t,run,mem,stop,regs⟩ := ih (s := u) more tl
    refine ⟨t,.no (decide_eq_false (fun h => nz (hd.symm.trans h)))
      (.no (decide_eq_false (fun h => nl (hd.symm.trans h))) (.assign (.jump run))),mem,?_,
      fun i hi => (regs i hi).trans (ite_eq_right hi)⟩
    change t.regs R.stop = s.regs R.stop + 1 + line.length at stop
    rw [stop,List.length_cons]; omega

structure Row (line : Cells) (s t : St) : Prop where
  run : Run B.row s B.dispatch t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.stop → i ≠ R.p → i ≠ R.ch → i ≠ R.start → i ≠ R.key → t.regs i = s.regs i
  stop : t.regs R.stop = s.regs R.line + line.length
  start : t.regs R.start = t.regs R.line
  p : t.regs R.p = s.regs R.line + min (token line).length 9
  defKey : t.regs R.key = 1651430 ↔ token line = ascii "def"
  thmKey : t.regs R.key = 513774154724077 ↔ token line = ascii "theorem"
  named : t.regs R.key = 8271880303297526131 ↔ token line = ascii "registers"

theorem row (ok : Clean line) (endCh : sep = 10 ∨ sep = 0) (live : line ≠ [] ∨ sep = 10)
    (data : At s.mem (s.regs R.line) (line ++ [sep])) : ∃ t, Row line s t := by
  have nz : s.mem (s.regs R.line) ≠ 0 := by
    cases line with
    | nil => rw [(At_cons.mp data).1,live.resolve_left (not_not_intro rfl)]; decide
    | cons c line => rw [(At_cons.mp data).1]; exact (ok c (.head _)).1
  obtain ⟨u,run,mem,stop,regs⟩ := scan (s := setReg s R.stop (s.regs R.line)) ok endCh data
  have same (i) (h : i ≠ R.stop) : u.regs i = s.regs i := (regs i h).trans (ite_eq_right h)
  have ptr := same R.line (by decide)
  change u.mem = s.mem at mem
  change u.regs R.stop = s.regs R.line + line.length at stop
  have asc : ∀ c ∈ line, c ≤ 127 := fun c hc => (ok c hc).2.2
  have bytes : At u.mem (u.regs R.line) line := by rw [mem,ptr]; exact (At_append.mp data).1
  obtain ⟨t,out⟩ := tokenKeyword (s := setReg u R.p (u.regs R.line)) asc bytes
    (by change u.regs R.line + line.length = u.regs R.stop; rw [ptr,stop])
    (fun h => False.elim (h rfl))
  have valid := Word.token_valid asc
  refine ⟨t,.no (decide_eq_false nz) (.assign (.label (run.trans (.assign (.label out.run))))),
    out.mem.trans mem,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i a b c d e => (out.regs i b c d e).trans ((ite_eq_right b).trans (same i a))
  · exact (out.regs _ (by decide) (by decide) (by decide) (by decide)).trans stop
  · exact out.start.trans (out.regs R.line (by decide) (by decide) (by decide) (by decide)).symm
  · rw [out.p,←ptr]; rfl
  all_goals
    rw [out.key]
    exact Word.compare valid _ _ (by unfold Word.Valid; decide) (by decide) rfl (by decide)

theorem declared (out : Row line s t) (decl : declaration line = true) :
    Run B.dispatch t B.declaration t ∧ t.regs R.p = s.regs R.line + (token line).length := by
  simp only [declaration,Bool.or_eq_true,beq_iff_eq] at decl
  have short : (token line).length ≤ 9 := by rcases decl with eq|eq <;> rw [eq] <;> decide
  refine ⟨.no (decide_eq_false (not_not_intro out.start)) ?_,by rw [out.p,Nat.min_eq_left short]⟩
  by_cases hit : t.regs R.key = 1651430
  · exact .yes (decide_eq_true hit) .refl
  · have thm := out.thmKey.mpr (decl.resolve_left (mt out.defKey.mpr hit))
    exact .no (decide_eq_false hit) (.yes (decide_eq_true thm) .refl)

theorem declRow (readOk : read line = some d) (ok : Clean line) (endCh : sep = 10 ∨ sep = 0)
    (data : At s.mem (s.regs R.line) (line ++ [sep])) :
    ∃ t, Row line s t ∧ Run B.row s B.declaration t ∧
      t.regs R.p = s.regs R.line + (token line).length := by
  have decl := (read_exact readOk).1
  have ne : line ≠ [] := by intro nil; rw [nil] at decl; contradiction
  obtain ⟨t,out⟩ := row ok endCh (.inl ne) data
  obtain ⟨path,p⟩ := declared out decl
  exact ⟨t,out,out.run.trans path,p⟩

theorem header (readOk : read line = some d) (ok : Clean line) (endCh : sep = 10 ∨ sep = 0)
    (data : At s.mem (s.regs R.line) (line ++ [sep])) (mode : s.regs R.mode ≠ 0) :
    ∃ t, Header line s t := by
  obtain ⟨t,out,run,p⟩ := declRow readOk ok endCh data
  have diff : t.regs R.mode ≠ 0 := by
    rw [out.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact mode
  exact ⟨t,run.trans (.yes (decide_eq_true diff) .refl),out.mem,out.stop,p,out.defKey,out.regs⟩

end FormLang.Stage2.ModuleGuest.Root
