import FormLang.Stage2.ModuleGuestRootBody

/-! The root loop stops just before the first local declaration, or at
the section terminator. A trailing empty row contributes no opcode. Its
preceding LF is still part of a raw program. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {line : Cells} {body suffix : List Cells} {k sep : Nat}

/-- A physical row ends at a real LF when there is a suffix, even an
empty final row. Only the final row sees the section's NUL. -/
theorem firstData {m : Nat → Nat} {p : Nat}
    (data : At m p ([10].intercalate (line :: suffix) ++ [0])) :
    ∃ sep, (sep = 10 ∨ sep = 0) ∧ At m p (line ++ [sep]) := by
  cases suffix with
  | nil => exact ⟨0,.inr rfl,by simpa using data⟩
  | cons l ls =>
    simp only [List.intercalate_cons_cons,List.append_assoc,List.cons_append] at data
    obtain ⟨bytes,rest⟩ := At_append.mp data
    exact ⟨10,.inl rfl,At_append.mpr ⟨bytes,At_cons.mpr ⟨(At_cons.mp rest).1,At_nil _ _⟩⟩⟩

private theorem delimiter (out : BodyRow line k s t) (lo : 5001 < s.regs R.line)
    (data : At s.mem (s.regs R.line) (line ++ [sep])) : t.mem (t.regs R.stop) = sep := by
  rw [out.stop,out.stable.frame _ (by omega)]
  exact (At_cons.mp (At_append.mp data).2).1

private theorem any_cons (line : Cells) (body : List Cells) :
    ([10].intercalate (line :: body)).any opcode = true ↔
      line.any opcode = true ∨ ([10].intercalate body).any opcode = true := by
  cases body with
  | nil => simp
  | cons b bs => simp [List.intercalate_cons_cons,show opcode 10 = false by decide]

theorem chars_cons : SysChars ([10].intercalate (line :: body)) ↔
    SysChars line ∧ SysChars ([10].intercalate body) := by
  cases body with
  | nil => simp [SysChars]
  | cons b bs =>
    rw [List.intercalate_cons_cons,List.append_assoc,List.singleton_append]
    simp only [SysChars,List.forall_mem_append,List.forall_mem_cons,show space 10 = true by decide,
      true_or,true_and]

structure Walk (body suffix : List Cells) (k : Nat) (s t : St) : Prop where
  run : Run B.row s (if suffix = [] then B.section_done else B.row) t
  stable : Stable s t
  linePtr : t.regs R.line + ([10].intercalate suffix).length =
    s.regs R.line + ([10].intercalate (body ++ suffix)).length
  kind : t.regs R.kind = k
  seen : t.mem 5001 ≠ 0 ↔ s.mem 5001 ≠ 0 ∨ k = 2 ∨ ([10].intercalate body).any opcode = true

private theorem empty_choice (lang : select s [] = k) : s.regs R.kind = k := by
  have no : token [] ≠ ascii "registers" := by decide
  simpa [select,no] using lang

private theorem last (data : At s.mem (s.regs R.line) (line ++ [0])) (ok : Clean line)
    (ord : ordinary line = true) (lo : 5001 < s.regs R.line) (mode : s.regs R.mode = 0)
    (seen : s.regs R.kind = 2 → s.mem 5001 ≠ 0) (lang : select s line = k)
    (valid : k ≠ 2 → SysChars line) : ∃ t, Walk [line] [] k s t := by
  by_cases empty : line = []
  · subst line
    have kind := empty_choice lang
    refine ⟨s,.yes (decide_eq_true (At_cons.mp data).1) .refl,.refl,rfl,kind,.inl,?_⟩
    intro h
    rcases h with a|b|c
    · exact a
    · exact seen (kind.trans b)
    · contradiction
  obtain ⟨t,out⟩ := bodyRow ok ord (.inr rfl) (.inl empty) data lo mode seen lang valid
  let u := setReg t R.line (t.regs R.stop)
  have finish : Run B.next t B.section_done u :=
    .assign (.yes (decide_eq_true (delimiter (t := t) out lo data)) .refl)
  refine ⟨u,out.run.trans finish,out.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,
    ?_,out.kind,?_⟩
  · simpa [u,setReg] using out.stop
  · simpa [u,setReg] using out.seen

theorem advanceBody (data : At s.mem (s.regs R.line) (line ++ 10 :: ([10].intercalate suffix ++ [0])))
    (ok : Clean line) (ord : ordinary line = true) (lo : 5001 < s.regs R.line) (mode : s.regs R.mode = 0)
    (seen : s.regs R.kind = 2 → s.mem 5001 ≠ 0) (lang : select s line = k)
    (valid : k ≠ 2 → SysChars line) :
    ∃ t, Run B.row s B.row t ∧ Stable s t ∧ t.regs R.line = s.regs R.line + line.length + 1 ∧
      t.regs R.kind = k ∧ (t.mem 5001 ≠ 0 ↔ s.mem 5001 ≠ 0 ∨ k = 2 ∨ line.any opcode = true) ∧
      At t.mem (t.regs R.line) ([10].intercalate suffix ++ [0]) := by
  obtain ⟨bytes,rest⟩ := At_append.mp data
  obtain ⟨hd,tl⟩ := At_cons.mp rest
  have first : At s.mem (s.regs R.line) (line ++ [10]) :=
    At_append.mpr ⟨bytes,At_cons.mpr ⟨hd,At_nil _ _⟩⟩
  obtain ⟨t,out⟩ := bodyRow ok ord (.inl rfl) (.inr rfl) first lo mode seen lang valid
  let u := setReg (setReg t R.line (t.regs R.stop)) R.line (t.regs R.stop + 1)
  have nz : t.mem (t.regs R.stop) ≠ 0 := by rw [delimiter out lo first]; decide
  have go : Run B.next t B.row u := .assign (.no (decide_eq_false nz) (.assign (.jump .refl)))
  have linePtr : u.regs R.line = s.regs R.line + line.length + 1 := congrArg (· + 1) out.stop
  refine ⟨u,out.run.trans go,out.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩,
    linePtr,out.kind,out.seen,?_⟩
  rw [linePtr]; exact At_frame tl fun a ha _ => out.stable.frame a (by omega)

/-- No assumptions on the nonprogram suffix. In particular, a blank Sys
row before that suffix does advance past a real LF. -/
theorem walk (data : At s.mem (s.regs R.line) ([10].intercalate (body ++ suffix) ++ [0]))
    (ok : ∀ line ∈ body, Clean line) (ord : ∀ line ∈ body, ordinary line = true)
    (lo : 5001 < s.regs R.line) (root : s.regs R.root ≤ s.regs R.line) (mode : s.regs R.mode = 0)
    (seen : s.regs R.kind = 2 → s.mem 5001 ≠ 0) (lang : select s (body.headD []) = k)
    (valid : k ≠ 2 → SysChars ([10].intercalate body)) : ∃ t, Walk body suffix k s t := by
  induction body generalizing s with
  | nil =>
    have kind := empty_choice lang
    refine ⟨s,?_,.refl,rfl,kind,.inl,?_⟩
    · split
      · rename_i nil; subst suffix
        exact .yes (decide_eq_true (At_cons.mp data).1) .refl
      · exact .refl
    · rintro (a|b|c)
      · exact a
      · exact seen (kind.trans b)
      · contradiction
  | cons line body ih =>
    obtain ⟨clean,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨row,rows⟩ := List.forall_mem_cons.mp ord
    have first := fun h => (chars_cons.mp (valid h)).1
    by_cases empty : body ++ suffix = []
    · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
      exact last (by simpa using data) clean row lo mode seen lang first
    have eq : [10].intercalate ((line :: body) ++ suffix) =
        line ++ 10 :: [10].intercalate (body ++ suffix) := by
      rw [List.cons_append,List.intercalate_cons_of_ne_nil empty,List.append_assoc]; rfl
    rw [eq,List.append_assoc,List.cons_append] at data
    obtain ⟨u,path,frame,pos,kind,found,tail⟩ := advanceBody data clean row lo mode seen lang first
    have behind : u.regs R.root < u.regs R.line := by rw [frame.root,pos]; omega
    obtain ⟨t,out⟩ := ih tail rest rows (by omega) (Nat.le_of_lt behind) (frame.mode.trans mode)
      (fun e => found.mpr (.inr (.inl (kind.symm.trans e))))
      (by simp [select,Ne.symm (Nat.ne_of_lt behind),kind]) (fun h => (chars_cons.mp (valid h)).2)
    refine ⟨t,path.trans out.run,frame.trans out.stable,?_,out.kind,?_⟩
    · rw [out.linePtr,pos,eq,List.length_append,List.length_cons]; omega
    · rw [out.seen,found,any_cons]
      simp only [or_assoc,or_left_comm,or_comm,or_self_left]

end FormLang.Stage2.ModuleGuest.Root
