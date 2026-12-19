import FormLang.Stage2.HostedProofHeadingScan

/-! The hosted name loop checks the cumulative declaration count before
reading each identifier. Its pointer advances once past every separator.
The only possible back edge is LF in a final term job. -/
namespace FormLang.Stage2.HostedProof.Heading
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h : RAM} {j : Job} {a n z : Nat} {s : St} {name : Cells} {ns : List Cells}

/-- Stable data while `count` and `p` are still moving through the heading. -/
structure Selected (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  keep : Keep h s.mem
  clear : Clear s.mem
  regs : Regs h n s
  kind : s.regs R.kind = j.kind
  names : s.regs R.names = a + 1
  tag : s.mem 12007 = j.kind

private def beginName (s : St) :=
  setReg (setReg s R.start (s.regs R.p)) R.count (s.regs R.count + 1)

private theorem begin_path (ctx : Context h j a n) (sel : Selected h j a n s)
    (more : s.regs R.count < j.names.length) : Run B.name s B.letter (beginName s) [] := by
  have checked := sel.regs.checked
  have total := ctx.count
  have size := ctx.layout.count
  have expected := sel.keep.header 12004 (by decide)
  have inc : s.regs R.count + 1 < 2^64 := by omega
  have add : s.regs R.checked + (s.regs R.count + 1) < 2^64 := by omega
  have fit : ¬ s.regs R.checked + (s.regs R.count + 1) > s.mem 12004 := by omega
  exact Run.assign trivial (Run.assign ⟨trivial,trivial,inc⟩
    (Run.no (decide_eq_false fit) ⟨trivial,trivial,add⟩ ⟨trivial,show 12004 < 33554432 by decide⟩
      (Run.label Run.refl)))

private theorem end_path (nonempty : s.regs R.p ≠ s.regs R.start)
    (inc : s.regs R.p + 1 < 2^64) (ch : s.regs R.ch = z)
    (sep : z = 0 ∨ z = 10 ∧ s.regs R.kind = 3) :
    Run B.name_end s (if z = 0 then B.payload else B.name) (setReg s R.p (s.regs R.p + 1)) [] := by
  refine Run.no (decide_eq_false nonempty) trivial trivial (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  rcases sep with rfl | ⟨rfl,term⟩
  · exact Run.yes (l := .payload) (decide_eq_true ch) trivial trivial Run.refl
  · exact Run.no (decide_eq_false (show s.regs R.ch ≠ 0 by omega)) trivial trivial
      (Run.no (decide_eq_false (not_not_intro term)) trivial trivial (Run.jump (l := .name) Run.refl))

private theorem word (ctx : Context h j a n) (sel : Selected h j a n s)
    (hit : name ∈ j.names) (data : At s.mem (s.regs R.p) (name ++ [z]))
    (bound : s.regs R.p + name.length < textAt a j)
    (more : s.regs R.count < j.names.length) (sep : z = 0 ∨ z = 10 ∧ j.kind = 3) :
    ∃ t, Run B.name s (if z = 0 then B.payload else B.name) t [] ∧ Selected h j a n t ∧
      t.mem = s.mem ∧ t.regs R.p = s.regs R.p + name.length + 1 ∧
      t.regs R.count = s.regs R.count + 1 := by
  obtain ⟨nonempty,letters⟩ := ctx.letters hit
  have inside := ctx.text_bound
  have limit := ctx.layout.end_bound
  have last := sel.regs.end
  have cap := ctx.name_limit
  have names := sel.names
  have mode := sel.regs.budget
  have budgetMax : budget (large (h 12012)) ≤ 786432 := by cases large (h 12012) <;> decide
  have small : s.regs R.names + s.regs R.budget < 2^64 := by unfold textAt at inside; omega
  have delim : z = 0 ∨ z = 10 := sep.imp_right And.left
  obtain ⟨u,path,mem,pos,ch,eq⟩ := scan (s := beginName s) data delim letters
    (show s.regs R.p + name.length < s.regs R.end by omega)
    (show s.regs R.p + name.length ≤ s.regs R.names + s.regs R.budget by omega)
    (show s.regs R.end ≤ 16777216 by omega) small
  change u.regs R.p = s.regs R.p + name.length at pos
  change u.mem = s.mem at mem
  have kind : u.regs R.kind = j.kind := (eq _ (by decide) (by decide)).trans sel.kind
  have start : u.regs R.start = s.regs R.p := eq _ (by decide) (by decide)
  have len := List.length_pos_iff.mpr nonempty
  have done := end_path (s := u) (by omega) (by omega) ch (by rw [kind]; exact sep)
  refine ⟨_,(begin_path ctx sel more).thenSilent (path.thenSilent done),?_,mem,
    congrArg (· + 1) pos,eq _ (by decide) (by decide)⟩
  refine ⟨mem.symm ▸ sel.keep,mem.symm ▸ sel.clear,sel.regs.transport ?_,kind,
    (eq _ (by decide) (by decide)).trans names,mem.symm ▸ sel.tag⟩
  intro r hr
  have np : r ≠ R.p := by rintro rfl; revert hr; decide
  have nc : r ≠ R.ch := by rintro rfl; revert hr; decide
  have nn : r ≠ R.count := by rintro rfl; revert hr; decide
  have ns : r ≠ R.start := by rintro rfl; revert hr; decide
  exact (ite_eq_right np).trans ((eq r np nc).trans ((ite_eq_right nn).trans (ite_eq_right ns)))

/-- `ns` is the unvisited suffix of the original heading. The position and
count equations include this suffix so that both bounds hold at every step. -/
theorem loop (ctx : Context h j a n) (sel : Selected h j a n s)
    (nonempty : ns ≠ []) (subset : ∀ w ∈ ns, w ∈ j.names)
    (data : At s.mem (s.regs R.p) (heading ns))
    (span : s.regs R.p + (heading ns).length = textAt a j)
    (count : s.regs R.count + ns.length = j.names.length) :
    ∃ t, Run B.name s B.payload t [] ∧ Payload h j a n t ∧ t.mem = s.mem := by
  induction ns generalizing s with
  | nil => contradiction
  | cons name ns ih =>
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp subset
    rw [List.length_cons] at count
    cases ns with
    | nil =>
      rw [heading_single] at data span
      simp only [List.length_append,List.length_cons,List.length_nil] at span count
      obtain ⟨t,path,post,mem,pos,total⟩ := word ctx sel hit data (by omega) (by omega) (.inl rfl)
      exact ⟨t,path,⟨⟨post.keep,post.clear,post.regs,post.kind,by omega,post.names,post.tag⟩,
        by omega⟩,mem⟩
    | cons next ns =>
      rw [heading_cons,At_append,At_cons] at data
      rw [heading_cons,List.length_append,List.length_cons] at span
      rw [List.length_cons] at count
      have term : j.kind = 3 := ctx.arity.resolve_right (by omega)
      have first : At s.mem (s.regs R.p) (name ++ [10]) :=
        At_append.mpr ⟨data.1,At_cons.mpr ⟨data.2.1,At_nil _ _⟩⟩
      obtain ⟨t,path,post,mem,pos,total⟩ := word ctx sel hit first (by omega) (by omega) (.inr ⟨rfl,term⟩)
      obtain ⟨u,tail,ready,same⟩ := ih post (by simp) rest (by rw [mem,pos]; exact data.2.2)
        (by omega) (by rw [List.length_cons]; omega)
      exact ⟨u,path.thenSilent tail,ready,same.trans mem⟩

end FormLang.Stage2.HostedProof.Heading
