import FormLang.Stage2.ImportsGuestDfsScan

/-! `visit` pushes a physical node and writes its state-1 mark. This is
used for the root and for every fresh, present, non-ancestor dependency. -/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

variable {files : List File} {stack : Stack} {st : State} {name src key rest : Cells}
  {d : Dict} {s : St} {active : List Cells}

theorem Bank.paint {next : List Cells} {after : State} {v : Nat} (a : Bank files active st d s)
    (nz : d key ≠ 0) (change : stamps next after = fun x => if x = key then v else stamps active st x) :
    Bank files next after d (store s (d key + 4) v) := by
  have loc := a.db.trie.bounds _ nz
  obtain ⟨db,mark⟩ := a.db.mark nz v
  refine ⟨db,?_,a.mode,a.limit,(ite_eq_right (show 524287 ≠ d key + 4 by omega)).trans a.unpublished⟩
  change field d (Isa.upd s.mem (d key + 4) v) 4 = _
  rw [mark,change,a.marks]

private theorem visit_stamp : stamps (path key stack) st =
    fun x => if x = key then 1 else stamps (stems stack) st x := by
  funext x
  by_cases hit : x = key <;> simp [stamps,path,hit]

def arrived (s : St) : St :=
  let t := store s (s.regs R.sp) (s.regs R.node)
  let u := store t (s.regs R.node + 4) 1
  setReg (setReg u R.p (u.mem (s.regs R.node + 3))) R.pending 0

theorem visit (bank : Bank files (stems stack) st d s) (queue : Queue s st.missing)
    (depth : stack.length ≤ 63) (top : s.regs R.sp = sp stack) (saved : Saved d s.mem stack)
    (file : (key,src) ∈ files) (node : s.regs R.node = d key) (bytes : Bytes src)
    (out : Written s (emit st.done)) (room : Room s (fuel files key stack st.done src)) :
    Run B.visit s B.next_line (arrived s) ∧ Scan files key stack st src d (arrived s) := by
  have nz := bank.db.live file
  have pos := bank.db.trie.bounds _ nz
  change 4800000 ≤ d key ∧ _ at pos
  have bounds : 5002 ≤ s.regs R.sp ∧ s.regs R.sp ≤ 5128 := by rw [top,sp]; omega
  let t := store s (s.regs R.sp) (s.regs R.node)
  have first : Bank files (stems stack) st d t :=
    bank.frame rfl rfl rfl (ite_eq_right (by omega)) (ite_eq_right (by omega))
      (fun _ _ => ite_eq_right (by omega))
  have b : Bank files (path key stack) st d (arrived s) := by
    have painted := first.paint (key := key) (v := 1) nz visit_stamp
    rw [←node] at painted
    exact ⟨painted.db,painted.marks,painted.mode,painted.limit,painted.unpublished⟩
  have same (i : Nat) (hi : i < 4800000) (ne : i ≠ s.regs R.sp) : (arrived s).mem i = s.mem i := by
    change Isa.upd t.mem (s.regs R.node + 4) 1 i = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact ite_eq_right ne
  have nodeAt : (arrived s).mem (sp stack) = d key := by
    rw [←top]
    change Isa.upd t.mem (s.regs R.node + 4) 1 _ = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact (ite_eq_left rfl).trans node
  have active : Active files key stack st d (arrived s) := by
    have := queue.bound
    refine ⟨b,queue.frame rfl (fun i _ _ => same _ (by omega) (by omega)),depth,top,
      saved.frame (.refl _) ?_ ?_,nz,nodeAt⟩
    · exact fun _ _ _ => same _ (by omega) (by omega)
    · exact fun _ _ _ => same _ (by omega) (by omega)
  refine ⟨Run.store (Run.store (Run.assign (Run.label (Run.assign (Run.label Run.refl))))),
    active,bytes,?_,rfl,out.frame rfl ?_,room.out,room.requests,room.heap⟩
  · have text := b.db.source file
    rw [←node] at text
    exact text
  · have := room.out; exact fun _ _ _ => same _ (by omega) (by omega)

private def init (s : St) :=
  let t := setReg (setReg s R.mode 2) R.requests 1850000
  setReg (setReg t R.sp 5002) R.node (s.regs R.root)

theorem start {f : File} {fs : List File} (ok : Snapshot true (f :: fs)) (a : Ready f (f :: fs) d s) :
    ∃ t, Run B.resolve s B.next_line t ∧ Scan (f :: fs) f.1 [] {} f.2 d t := by
  have entry : Run B.resolve s B.visit (init s) :=
    Run.assign (Run.assign (Run.assign (Run.assign (Run.label Run.refl))))
  have bank : Bank (f :: fs) (stems []) {} d (init s) :=
    ⟨a.db,by
      funext x
      change field d s.mem 4 x = _
      rw [a.marks]; simp [stamps,stems],rfl,a.limit,a.unpublished⟩
  have queue : Queue (init s) [] := ⟨At_nil _ _,rfl,by exact (by decide : 1850000 ≤ 2636432)⟩
  have out : Written (init s) (emit []) := ⟨At_nil _ _,a.out⟩
  obtain ⟨cap,heap⟩ := initialRoom ok a
  have room : Room (init s) (fuel (f :: fs) f.1 [] [] f.2) := by
    refine ⟨?_,?_,heap⟩
    · change s.regs R.out + _ ≤ _; rw [a.out]; omega
    · change 1850000 + _ ≤ _; omega
  obtain ⟨first,begin⟩ := visit (stack := []) bank queue (by decide) rfl trivial (.head _)
    a.rootNode (ok.bytes _ (.head _)).2 out room
  exact ⟨_,entry.trans first,begin⟩

end FormLang.Stage2.ImportsGuest.Dfs
