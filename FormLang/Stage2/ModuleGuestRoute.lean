import FormLang.Stage2.ModuleGuestHeader

/-! A `def` reaches `term` immediately. Only theorem bodies are searched
for a recognized rule. The search never changes the symbol table or the
slices retained for copying names and original source lines. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost

structure Routed (trie : TrieAPI) (prior : List Decl) (d : Decl) (s t : St) : Prop where
  run : Run B.row s (if d.rule = .term then B.term else B.job) t
  reg : Registered trie prior d s t
  affine : d.rule = .affine → t.regs R.kind = 5
  logic : ∀ p, d.rule = .logic p → t.regs R.kind = 4 ∧ LogicSlice p t

variable {trie : TrieAPI} {s t : St} {d : Decl} {x : Bound} {xs : List Bound}
  {src : Source} {body : Cells} {prior : List Decl}

private theorem body_data (clean : ∀ c ∈ d.line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127)
    (read : readName (d.line.dropWhile (!space ·)) 58 = some (d.name,body)) :
    body.length < d.line.length ∧ ∀ c ∈ body, 1 ≤ c ∧ c ≤ 127 := by
  obtain ⟨_,_,lead,gap,eq⟩ := name_span read
  have split := (line_split d).symm
  rw [eq] at split
  constructor
  · have len := congrArg List.length split
    simp only [List.length_append,List.length_cons] at len
    omega
  · intro c hc
    have := clean c (by rw [split]; simp [hc])
    omega

private theorem via_rule (rules : RuleAPI) (claim : HeaderPath.Claimed trie prior d body s t)
    (notDef : token d.line ≠ ascii "def") (sub : body.length < d.line.length)
    (clean : ∀ c ∈ body, 1 ≤ c ∧ c ≤ 127) (parsed : classify body = some d.rule) :
    ∃ u, Routed trie prior d s u := by
  let v := setReg t R.p (t.regs R.p + 1)
  have ne : t.regs R.kind ≠ 3 := fun eq => notDef (claim.kind.mp eq)
  have step : Run B.classify t B.statement_space v :=
    .no (decide_eq_false ne) (.assign (.label .refl))
  have before : t.regs R.line < t.regs R.p + 1 := by
    have := claim.stop; have := claim.reg.data.stop; omega
  have high := Nat.le_trans claim.reg.data.first (Nat.le_of_lt before)
  obtain ⟨u,out⟩ := rules.run (s := v) parsed clean before high claim.text claim.stop
  have reg : Registered trie prior d s v := claim.reg.move rfl (by
    intro i notP _ _ _ _ _ _ _; simp [v,setReg,notP])
  exact ⟨u,claim.run.trans (step.trans out.run),reg.move out.mem out.regs,out.affine,out.logic⟩

theorem route (root : RootAPI) (rules : RuleAPI) (spec : RowSpec src xs x)
    (loc : LineAt x.decl s) (live : trie.Live (previous xs) s) :
    ∃ t, Routed trie (previous xs) x.decl s t := by
  obtain ⟨_,_,_,body,read,parsed⟩ := read_exact spec.parsed
  obtain ⟨t,claim⟩ := HeaderPath.run root spec loc live read
  by_cases defn : token x.decl.line = ascii "def"
  · rw [ite_eq_left defn] at parsed
    have tag := (Option.some.inj parsed).symm
    have direct : Run B.classify t B.term t := .yes (decide_eq_true (claim.kind.mpr defn)) .refl
    refine ⟨t,?_,claim.reg,?_,?_⟩
    · rw [ite_eq_left tag]; exact claim.run.trans direct
    · rw [tag]; intro eq; contradiction
    · rw [tag]; intros; contradiction
  · rw [ite_eq_right defn] at parsed
    obtain ⟨sub,clean⟩ := body_data spec.clean read
    exact via_rule rules claim defn sub clean parsed

end FormLang.Stage2.ModuleGuest
