import FormLang.Stage2.ModuleGuestSection
import FormLang.Stage2.ModuleGuestSpan

/-! Join the root program scan to the two declaration passes. The first
NUL switches to the *saved* local cursor in word 5002. The second NUL
reaches `finish` with exactly the complete assignment table consumed. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1

structure Primed (trie : TrieAPI) (p : Plan) (imp root : Cells) (s t : St) : Prop where
  run : Run B.entry s B.row t
  stage : Stage trie p.source [] t
  mode : t.regs R.mode = 1
  line : t.regs R.line = 8500000
  localPtr : t.mem 5002 = rootBase imp + root.length - (lines p.source.locals).length
  frame : ∀ a, (a < 5000 ∨ 5007 < a) → (a < 524285 ∨ 524287 < a) →
    (a < 1048576 ∨ t.regs R.out ≤ a) → t.mem a = s.mem a

/-- Full frame after the two scans. The end of the live output range
advances once more only when the joined term job is nonempty. -/
structure Gathered (trie : TrieAPI) (p : Plan) (s t : St) : Prop where
  run : Run B.entry s B.finish t
  stage : Stage trie p.source p.assigned t
  frame : ∀ a, (a < 5000 ∨ 5007 < a) → (a < 524285 ∨ 524287 < a) →
    (a < 1048576 ∨ t.regs R.out ≤ a) → (a < 2100000 ∨ t.regs R.names ≤ a) →
    (a < 2900000 ∨ t.regs R.terms ≤ a) → (a < 3700000 ∨ 8500000 ≤ a) → t.mem a = s.mem a

variable {trie : TrieAPI} {s t u : St} {p : Plan} {imp root : Cells} {xs : List Bound}

theorem prime (r : RootAPI) (trie : TrieAPI) (ok : Planned true imp root p)
    (input : Input imp root s) : ∃ t, Primed trie p imp root s t := by
  obtain ⟨u,init⟩ := Span.ready input ok.parsed.span
  obtain ⟨t,head⟩ := r.run ok.parsed init.toRootInput
  have empty : t.mem 5000 = 0 := (head.frame _ (by decide) (by decide) (.inl (by decide))).trans init.empty
  have heap := head.heap.trans init.heap
  have count : t.mem 524285 = 0 := (head.frame _ (by decide) (by decide) (.inl (by decide))).trans init.count
  have cap : Capacity p.source [] := capacity ok (ys := p.assigned) rfl
  have words : sent p.source [] = preamble p.source := by simp [sent]
  have stream : Stream (sent p.source []) t := by rw [words]; exact ⟨head.program,head.out⟩
  have buf : Joined (terms []) t := ⟨At_nil _ _,head.names.trans init.names,
    At_nil _ _,head.terms.trans init.terms,fun h => False.elim (h rfl)⟩
  have start : Stage trie p.source [] t := ⟨trie.init empty heap,count,stream,buf,cap⟩
  refine ⟨t,init.run.trans head.run,start,head.mode,head.line,head.localPtr,?_⟩
  intro a ctrl status out
  rw [head.out] at out
  exact (head.frame a (by omega) (by omega) out).trans (init.frame a ctrl status)

theorem Primed.high (h : Primed trie p imp root s t) {a : Nat} (big : 8500000 ≤ a) :
    t.mem a = s.mem a := by
  have := h.stage.ranges
  exact h.frame _ (by omega) (by omega) (by omega)

private theorem imported (ok : Parsed true imp root p.source) (input : Input imp root s)
    (primed : Primed trie p imp root s t) : SectionData p.source.imported t := by
  have eq : lines p.source.imported = imp := congrArg Prod.fst ok.exact
  have span := ok.span
  simp only [spanOK,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq] at span
  obtain ⟨text,rest⟩ := At_append.mp input.data
  have data : At s.mem 8500000 (imp ++ [0]) :=
    At_append.mpr ⟨text,At_cons.mpr ⟨(At_cons.mp rest).1,At_nil _ _⟩⟩
  refine ⟨by rw [primed.line]; exact Nat.le_refl _,by rw [primed.line,eq]; omega,?_,by rw [primed.mode]; decide,
    fun _ => ok.imports⟩
  rw [primed.line,eq]; exact At_frame data (fun _ lo _ => primed.high lo)

theorem Stage.switchToLocals {src : Source} (start : Stage trie src xs s) (mode : s.regs R.mode = 1) :
    ∃ t, Run B.section_done s B.row t ∧ Stage trie src xs t ∧ RowFrame s t ∧
      t.regs R.mode = 2 ∧ t.regs R.line = s.mem 5002 := by
  let t := setReg (setReg s R.line (s.mem 5002)) R.mode 2
  have path : Run B.section_done s B.row t := .yes (decide_eq_true mode) (.assign (.assign (.jump .refl)))
  exact ⟨t,path,start.move rfl rfl rfl rfl rfl,.same rfl rfl rfl (fun _ _ => rfl),rfl,rfl⟩

private theorem locals (ok : Parsed true imp root p.source) (input : Input imp root s)
    (prime : Primed trie p imp root s t) (fr : RowFrame t u) (done : Stage trie p.source xs u)
    (mode : u.regs R.mode = 2)
    (line : u.regs R.line = rootBase imp + root.length - (lines p.source.locals).length) :
    SectionData p.source.locals u := by
  obtain ⟨pre,eq⟩ := locals_suffix ok
  have bound := congrArg List.length eq
  rw [List.length_append] at bound
  have span := ok.span
  simp only [spanOK,budget,ite_true,Bool.and_eq_true,decide_eq_true_eq] at span
  have lo : 8500000 ≤ u.regs R.line := by rw [line]; unfold rootBase; omega
  have hi : u.regs R.line + (lines p.source.locals).length ≤ 9286433 := by
    rw [line]; unfold rootBase; omega
  have data := local_data ok (At_cons.mp (At_append.mp input.data).2).2
  rw [←line] at data
  refine ⟨lo,hi,At_frame data ?_,by omega,fun eq => False.elim (by omega)⟩
  intro k h _
  exact (fr.high done (by omega)).trans (prime.high (by omega))

theorem finish_locals (mode : s.regs R.mode = 2) : Run B.section_done s B.finish s :=
  .no (decide_eq_false (show s.regs R.mode ≠ 1 by omega)) (.yes (decide_eq_true mode) .refl)

private theorem gather_frame (a : Primed trie p imp root s t) (b : RowFrame t u)
    (i : Nat) (ctrl : i < 5000 ∨ 5007 < i) (status : i < 524285 ∨ 524287 < i)
    (out : i < 1048576 ∨ u.regs R.out ≤ i) (ns : i < 2100000 ∨ u.regs R.names ≤ i)
    (ts : i < 2900000 ∨ u.regs R.terms ≤ i) (heap : i < 3700000 ∨ 8500000 ≤ i) :
    u.mem i = s.mem i := by
  have ranges := a.stage.ranges; have advance := b.out
  exact (b.frame i (by unfold Apart; omega) (by omega) (by omega) (by omega)).trans
    (a.frame i ctrl status (by omega))

theorem gather (r : RootAPI) (rules : RuleAPI) (api : LogicAPI trie)
    (ok : Planned true imp root p) (input : Input imp root s) :
    ∃ t, Gathered trie p s t := by
  obtain ⟨v,a⟩ := prime r trie ok input
  obtain ⟨w,b⟩ := section_run r rules api ok (ys := p.assigned) (rest := p.source.locals)
    rfl a.stage (imported ok.parsed input a) ok.scope
  obtain ⟨xs,ys,pos,stage,scope⟩ := b.rest
  obtain ⟨u,path,localStage,frame,mode,line⟩ := stage.switchToLocals (b.mode.trans a.mode)
  have ptr := (line.trans (b.frame.low a.stage (by decide) (by unfold Apart; decide))).trans a.localPtr
  have data := locals ok.parsed input a (b.frame.trans frame) localStage mode ptr
  obtain ⟨t,c⟩ := section_run r rules api ok pos localStage data (rest := [])
    (by rw [List.append_nil]; exact scope)
  obtain ⟨front,tail,all,complete,empty⟩ := c.rest
  cases empty
  rw [List.append_nil] at all
  rw [←all] at complete
  exact ⟨t,a.run.trans (b.run.trans (path.trans (c.run.trans (finish_locals (c.mode.trans mode))))),complete,
    gather_frame a (b.frame.trans (frame.trans c.frame))⟩

end FormLang.Stage2.ModuleGuest
