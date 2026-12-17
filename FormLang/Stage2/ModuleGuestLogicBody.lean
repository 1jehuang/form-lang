import FormLang.Stage2.ModuleGuestLogicPrefix

/-! After the two publication stores the guest emits the original goal,
LF, one `intro;` per successful lookup, the untouched remaining script,
and its NUL. The two post-tested copy loops require nonempty slices. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {gs : List Cells} {xs : Cells} {p : Logic}

private def introduced (s : St) : St :=
  let a := burst s (s.regs R.out) [105,110,116,114,111,59]
  setReg (setReg a R.out (s.regs R.out + 6)) R.uses (s.regs R.uses - 1)

private theorem intro_step (nonzero : s.regs R.uses ≠ 0) :
    Run B.introduce s B.introduce (introduced s) ∧ Emit s (introduced s) (ascii "intro;") := by
  have wr := wrote_burst s (s.regs R.out) [105,110,116,114,111,59]
  refine ⟨.no (decide_eq_false nonzero) ?_,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨wr.data,wr.frame⟩,rfl⟩⟩
  exact .store (.store (.store (.store (.store (.store (.assign (.assign (.jump .refl))))))))

private theorem introduce (count : s.regs R.uses = gs.length) :
    ∃ t, Run B.introduce s B.tactics t ∧ Emit s t (intros gs) ∧ t.regs R.proof = s.regs R.proof := by
  induction gs generalizing s with
  | nil =>
    exact ⟨s,.yes (decide_eq_true count) .refl,.of_output (Output.nil s),rfl⟩
  | cons g gs ih =>
    rw [List.length_cons] at count
    obtain ⟨step,one⟩ := intro_step (s := s) (by omega)
    have dec : (introduced s).regs R.uses = gs.length := by
      change s.regs R.uses - 1 = gs.length; omega
    obtain ⟨t,path,rest,pf⟩ := ih dec
    exact ⟨t,step.trans path,one.append rest,pf⟩

private theorem tactics (src : Slice s R.proof xs) (ne : xs ≠ [])
    (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out + xs.length + 1 ≤ 2097152) :
    ∃ t, Run B.tactics s B.next t ∧ Emit s t (xs ++ [0]) := by
  let u := setReg s R.p (s.regs R.proof)
  have start : Run B.tactics s B.payload u := .assign (.label .refl)
  have before : Output s u [] := (Output.nil s).setP _
  have pos := src.lo
  obtain ⟨v,cp⟩ := Copy.run .payload (s := u) src.data ne src.stop
    (by change 5004 < s.regs R.out; omega)
    (by change s.regs R.out + xs.length ≤ s.regs R.proof; omega) (by intro h; contradiction)
  have close : Run B.payload_end v B.next (Output.put v 0) := .store (.assign (.jump .refl))
  have wr := before.append ((Output.of_copy cp rfl rfl).append (Output.one v 0))
  exact ⟨_,start.trans (cp.run.trans close),.of_output wr⟩

private theorem goal_copy (data : At s.mem (s.regs R.p) xs) (ne : xs ≠ [])
    (pos : 8500000 ≤ s.regs R.p) (len : s.regs R.p + xs.length = s.regs R.split)
    (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out + xs.length ≤ 2097152) :
    ∃ t, Run B.copy_goal s B.introduce t ∧ Output s t (xs ++ [10]) := by
  obtain ⟨v,cp⟩ := Copy.run .goal (s := s) data ne len
    (by change 5004 < s.regs R.out; omega)
    (by change s.regs R.out + xs.length ≤ s.regs R.p; omega) (by intro h; contradiction)
  have endGoal : Run B.goal_end v B.introduce (Output.put v 10) := .store (.assign (.label .refl))
  exact ⟨_,cp.run.trans endGoal,(Output.of_copy cp rfl rfl).append (Output.one v 10)⟩

theorem emit_body (count : s.regs R.uses = gs.length)
    (data : At s.mem (s.regs R.p) p.goal) (ne : p.goal ≠ [])
    (pos : 8500000 ≤ s.regs R.p) (len : s.regs R.p + p.goal.length = s.regs R.split)
    (src : Slice s R.proof p.tactics) (nonempty : p.tactics ≠ [])
    (lo : 1048576 ≤ s.regs R.out) (hi : s.regs R.out + (body p gs).length + 1 ≤ 2097152) :
    ∃ t, Run B.copy_goal s B.next t ∧ Emit s t (body p gs ++ [0]) := by
  rw [body_length] at hi
  obtain ⟨u,path,goal⟩ := goal_copy data ne pos len lo (by omega)
  have uses : u.regs R.uses = gs.length := (goal.regs _ (by decide) (by decide)).trans count
  obtain ⟨v,loop,ins,pf⟩ := introduce uses
  have pre := (Emit.of_output goal).append ins
  have out := pre.out
  rw [List.length_append,List.length_append,List.length_singleton,intros_length] at out
  have proof : v.regs R.proof = s.regs R.proof := pf.trans (goal.regs _ (by decide) (by decide))
  have words : Slice v R.proof p.tactics :=
    ⟨by rw [proof]; exact pre.keep src.data src.lo (by omega),by rw [proof]; exact src.lo,
      by rw [proof,pre.fixed.stop]; exact src.stop⟩
  obtain ⟨t,finish,last⟩ := tactics words nonempty (by omega) (by omega)
  refine ⟨t,path.trans (loop.trans finish),?_⟩
  simpa only [body,Logic.script,intros,List.append_assoc,List.cons_append,List.nil_append]
    using pre.append last

end FormLang.Stage2.ModuleGuest.Expansion
