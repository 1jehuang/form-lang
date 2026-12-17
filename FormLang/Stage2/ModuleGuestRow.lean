import FormLang.Stage2.ModuleGuestTerm
import FormLang.Stage2.ModuleGuestSpecial

/-! One complete declaration, including namespace reservation, name count,
rule search and dispatch, and the appropriate one of the three writes.
The term and direct-job branches reestablish the *same* prefix invariant. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ProofDriver (wire)

structure Processed (trie : TrieAPI) (src : Source) (xs : List Bound) (x : Bound) (s t : St) : Prop where
  run : Run B.row s B.next t
  stage : Stage trie src (xs ++ [x]) t
  stop : t.regs R.stop = s.regs R.line + x.decl.line.length
  mode : t.regs R.mode = s.regs R.mode
  frame : RowFrame s t

variable {s t u : St} {trie : TrieAPI} {x : Bound} {xs : List Bound} {src : Source}

theorem term_row (start : Stage trie src xs s) (spec : RowSpec src xs x)
    (head : Routed trie (previous xs) x.decl s t) (term : x.decl.rule = .term)
    (imported : s.regs R.mode = 1 → 64 ∉ x.decl.line) :
    ∃ u, Processed trie src xs x s u := by
  obtain ⟨stream,buf⟩ := head.reg.preserve start
  obtain ⟨sentEq,termEq⟩ := sent_term (xs := xs) (src := src) term
  have ns := spec.cap.names; have ts := spec.cap.terms
  rw [termEq] at ns ts
  obtain ⟨u,run,a⟩ := Term.run buf head.reg.data ns ts (fun h => imported (head.reg.mode.symm.trans h))
  obtain ⟨n,m⟩ := a.cursors buf
  have n0 := buf.namesPtr; have m0 := buf.termsPtr
  have closed := trie.close (d := x.decl) head.reg.marked (.inl term)
  have live := trie.live_frame closed (a.table (by omega) (by omega) (by omega))
  have count : u.mem 524285 = (xs ++ [x]).length := by
    rw [a.frame 524285 (by omega) (by omega),head.reg.count,start.count,List.length_append]; rfl
  have out : u.regs R.out = t.regs R.out := a.regs _ (by decide) (by decide) (by decide)
  have lim : t.regs R.out ≤ 2097152 := by rw [head.reg.out]; exact start.ranges.1.2
  have text := stream.move out (fun i lo hi => a.frame i (by omega) (by omega))
  have joined := a.joined buf head.reg.data.name_ne head.reg.data.line_ne (by omega)
  have stage : Stage trie src (xs ++ [x]) u := by
    refine ⟨?_,count,?_,?_,spec.cap⟩
    · rw [previous_snoc]; exact live
    · rw [sentEq]; exact text
    · rw [termEq]; exact joined
  have route := head.run
  rw [ite_eq_left term] at route
  refine ⟨u,route.trans run,stage,?_,?_,head.reg.rowFrame.trans a.row⟩
  · rw [a.regs R.stop (by decide) (by decide) (by decide),head.reg.data.stop,head.reg.line]
  · rw [a.regs R.mode (by decide) (by decide) (by decide),head.reg.mode]

private theorem special_row (api : LogicAPI trie) (start : Stage trie src xs s)
    (spec : RowSpec src xs x) (head : Routed trie (previous xs) x.decl s t)
    (other : x.decl.rule ≠ .term) (mode : s.regs R.mode ≠ 1) :
    ∃ u, Processed trie src xs x s u := by
  obtain ⟨stream,buf⟩ := head.reg.preserve start
  obtain ⟨j,u,hit,done⟩ := DirectJob.run api spec head stream (by rw [head.reg.mode]; exact mode) other
  obtain ⟨sentEq,termEq⟩ := sent_special (xs := xs) (src := src) hit
  have lim := spec.cap.out
  rw [sentEq,List.length_append] at lim
  have out := done.out; have pos := stream.out
  have hi : u.regs R.out ≤ 2097152 := by omega
  have count : u.mem 524285 = (xs ++ [x]).length := by
    rw [done.frame 524285 (by decide) (by decide) (by omega),head.reg.count,start.count,
      List.length_append]; rfl
  have text := stream.snoc done.data done.out (fun i lo lt => done.frame i (by omega) (by omega) (.inl lt))
  have ns : t.regs R.names ≤ 2886432 := by rw [head.reg.names]; exact start.ranges.2.1.2
  have ts : t.regs R.terms ≤ 3686432 := by rw [head.reg.terms]; exact start.ranges.2.2.2
  have joined := buf.move done.names done.terms
    (fun i lo lt => done.frame i (by omega) (by omega) (by omega))
  have stage : Stage trie src (xs ++ [x]) u := by
    refine ⟨?_,count,?_,?_,spec.cap⟩
    · rw [previous_snoc]; exact done.live
    · rw [sentEq]; exact text
    · rw [termEq]; exact joined
  have route := head.run
  rw [ite_eq_right other] at route
  exact ⟨u,route.trans done.run,stage,by rw [done.stop,head.reg.data.stop,head.reg.line],
    done.mode.trans head.reg.mode,head.reg.rowFrame.trans done.row⟩

theorem process (root : RootAPI) (rules : RuleAPI) (api : LogicAPI trie)
    (start : Stage trie src xs s) (spec : RowSpec src xs x) (loc : LineAt x.decl s)
    (imported : s.regs R.mode = 1 → x.decl.rule = .term ∧ 64 ∉ x.decl.line) :
    ∃ t, Processed trie src xs x s t := by
  obtain ⟨t,head⟩ := route root rules spec.opening loc start.live
  by_cases term : x.decl.rule = .term
  · exact term_row start spec head term (fun h => (imported h).2)
  · exact special_row api start spec head term (fun h => term (imported h).1)

end FormLang.Stage2.ModuleGuest
