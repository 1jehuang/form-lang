import FormLang.Stage2.HostedFileOpenSpec

/-!
# Slot 20: pinning the directory and checking its target

The second syscall is reached only when the first returned a nonnegative
signed descriptor. The target stat is relative to that returned descriptor,
never a new lookup of the parent. Even on ENOENT the input-only diagnostic
word stays unchanged.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort

/-! ## Shared frames for the two openat calls and their stat continuations -/

theorem open_keeps {s : St} (a : St) (r : Reply) (op : a.mem 9980 = 257)
    {i : Nat} (slots : i < 9980 ∨ 9999 < i) (eq : a.mem i = s.mem i) :
    Keeps s (serve a (sys a r).after) [sys a r] i := by
  have before : (sys a r).before i = s.mem i := (ite_eq_right (by omega : i ≠ 9999)).trans eq
  refine ⟨?_,fun e he => by rw [List.mem_singleton.mp he]; exact before⟩
  change (if i = 9987 then r.rc else kernel (sys a r).before r i) = _
  rw [ite_eq_right (by omega),kernel,show (sys a r).before 9980 = 257 from op,
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), before]

private theorem stat_flag (k : Stat.Kind) (s : St) (r : Reply) {e : Event}
    (he : e ∈ Stat.events k s r) : e.before 50008 = s.mem 50008 := by
  rw [Stat.events, List.mem_cons] at he
  have prior := Stat.prepare_frame k s (i := 50008) (by decide)
  rcases he with rfl | he
  · exact prior
  split at he
  · obtain rfl := List.mem_singleton.mp he
    exact (sys_stat_frame r (Stat.prepare_op k s) (i := 50008) (by decide) (by decide)
      (by decide)).trans prior
  · contradiction

theorem stat_keeps (k : Stat.Kind) (s : St) (r : Reply) (state : s.regs R.state ≠ 1)
    {i : Nat} (slots : i < 9980 ∨ 9999 < i) (stat : i < 54000 ∨ 54017 < i) (md : i ≠ 55000) :
    Keeps s (Stat.out k s r) (Stat.events k s r) i := by
  by_cases flag : i = 50008
  · subst i
    exact ⟨(Stat.missing k s r).trans (ite_eq_right (fun h => state h.1)),
      fun _ he => stat_flag k s r he⟩
  exact ⟨Stat.frame k s r slots stat md flag,fun _ he => Stat.before_frame k s r he slots stat md flag⟩

theorem Retained.bound {i : Fin 21} (h : Retained i) : i.val ≤ 10 := by
  rcases h with h | rfl | rfl
  · omega
  · decide
  · decide

/-! ## Directory open and target lookup -/

private def dirArgs (s : St) :=
  let u := store (store s 50007 6) 9980 257
  store (store (store u 9981 (s.regs R.parent)) 9982 268843456) 9983 589824

private def pinned (s : St) (r : Reply) :=
  setReg (serve (dirArgs s) (sys (dirArgs s) r).after) R.parent r.rc

private def lookup (s : St) (r : Reply) :=
  store (setReg (setReg (pinned s r) R.prior 0) R.state 3) 9982 268851456

private def observed (s : St) (o : OpenReplies) :=
  Stat.out .entry (lookup s o.directory) o.prior

private def saved (u : St) :=
  setReg (setReg (setReg u R.prior 1) R.dev (u.mem 54000)) R.ino (u.mem 54001)

private def selected (s : St) (o : OpenReplies) :=
  if o.prior.regular ∧ s.regs R.mode ≠ 5 then saved (observed s o) else observed s o

private theorem dir_record (s : St) (r : Reply) (cwd : s.regs R.parent = LinuxMetadata.atCwd) :
    Recorded (sys (dirArgs s) r) (.meta .directory r) := by
  refine .meta _ _ _ ?_
  change LinuxPort.Call.mk 257 (s.regs R.parent) 268843456 589824 _ _ _ = _
  rw [cwd]; rfl

private theorem dir_frame (s : St) (r : Reply) : Frame s (pinned s r) [sys (dirArgs s) r] := by
  intro i slots diag _
  have off : ∀ j, 9980 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have keep := open_keeps (s := s) (dirArgs s) r rfl slots (by simp [dirArgs, store, Isa.upd, off, diag])
  exact ⟨keep.frame, keep.before⟩

private theorem dir_reject (s : St) (r : Reply) (bad : r.rc > 2147483647) :
    Run B.directory s B.halt (pinned s r) [sys (dirArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  exact .sys r (.assign (.yes (decide_eq_true bad) .refl))

private theorem dir_accept (s : St) (r : Reply) (ok : ¬ r.rc > 2147483647) :
    Run B.directory s B.entry_stat (lookup s r) [sys (dirArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  refine .sys r (.assign (.no (decide_eq_false ok) ?_))
  exact .assign (.assign (.slot (.jump .refl)))

private theorem observed_regs (s : St) (o : OpenReplies) :
    (observed s o).regs = (lookup s o.directory).regs := Stat.regs ..

private theorem old_saved (s : St) (pass : s.regs R.mode ≠ 5) :
    Run B.old_entry s B.stage_name (saved s) [] := by
  have dev : 54000 < 33554432 := by decide
  have ino : 54001 < 33554432 := by decide
  refine .no (decide_eq_false pass) (.assign ?_)
  exact .assign' ⟨trivial,dev⟩ (.assign' ⟨trivial,ino⟩ (.label .refl))

private theorem old_run (s : St) (mode : Nat) (eq : s.regs R.mode = mode) :
    Run B.old_entry s (if mode ≠ 5 then B.stage_name else B.close_parent)
      (if mode ≠ 5 then saved s else s) [] := by
  by_cases exc : mode = 5
  · simp only [ite_eq_right (show ¬ mode ≠ 5 from fun ne => ne exc)]
    exact .yes (decide_eq_true (eq.trans exc)) .refl
  simp only [ite_eq_left exc]
  exact old_saved s (fun h => exc (eq.symm.trans h))

private theorem select_run (s : St) (o : OpenReplies) :
    Run (Stat.target (lookup s o.directory) o.prior) (observed s o)
      (if proceed (s.regs R.mode) o.prior then B.stage_name else B.close_parent)
      (selected s o) [] := by
  rw [Stat.target_three _ _ rfl, proceed, selected]
  have mode : (observed s o).regs R.mode = s.regs R.mode := by rw [observed_regs]; rfl
  by_cases reg : o.prior.regular = true
  · simp only [reg, ite_true, true_and, decide_eq_true_eq]
    exact old_run _ _ mode
  · simp only [ite_eq_right reg, ite_eq_right (show ¬ (o.prior.regular ∧ s.regs R.mode ≠ 5)
      from fun h => reg h.1), decide_eq_true_eq]
    exact .refl

private theorem select_mem (s : St) (o : OpenReplies) : (selected s o).mem = (observed s o).mem := by
  unfold selected; split <;> rfl

private theorem select_reg (s : St) (o : OpenReplies) (i : Fin 21) (lo : i.val ≤ 12) :
    (selected s o).regs i = (pinned s o.directory).regs i := by
  have away : ∀ j : Fin 21, 13 ≤ j.val → i ≠ j := by omega
  unfold selected
  split <;> simp [saved, setReg, observed_regs, lookup, store, away R.ino (by decide),
    away R.dev (by decide), away R.prior (by decide), away R.state (by decide)]

private theorem select_saved (s : St) (o : OpenReplies) (go : Naming s o) :
    (selected s o).regs R.prior = (if o.prior.regular then 1 else 0) ∧
    (o.prior.regular = true → (selected s o).regs R.dev = o.prior.fields.id.1 ∧
      (selected s o).regs R.ino = o.prior.fields.id.2) := by
  by_cases reg : o.prior.regular = true
  · have pass := go.2
    rw [proceed, ite_eq_left reg, decide_eq_true_eq] at pass
    simp only [selected, ite_eq_left (And.intro reg pass), ite_eq_left reg]
    exact ⟨rfl,fun _ => ⟨Stat.dev .entry _ o.prior,Stat.ino .entry _ o.prior⟩⟩
  simp only [selected, ite_eq_right reg, ite_eq_right (show ¬ (o.prior.regular ∧ s.regs R.mode ≠ 5)
    from fun h => reg h.1), observed_regs]
  exact ⟨rfl,fun h => False.elim (reg h)⟩

private theorem pinned_reg (s : St) (r : Reply) (i : Fin 21) (live : Retained i) :
    (pinned s r).regs i = s.regs i := by
  have ne : i ≠ R.parent := by
    intro eq
    have bound := live.bound
    rw [eq] at bound
    exact (by decide : ¬ R.parent.val ≤ 10) bound
  exact ite_eq_right ne

private theorem select_frame (s : St) (o : OpenReplies) :
    Frame s (selected s o) (sys (dirArgs s) o.directory :: Stat.events .entry (lookup s o.directory) o.prior) := by
  intro i slots diag scratch
  have start := dir_frame s o.directory slots diag scratch
  have prep : Keeps (pinned s o.directory) (lookup s o.directory) [] i :=
    .silent (ite_eq_right (by omega))
  have state : (lookup s o.directory).regs R.state ≠ 1 := by exact (by decide : 3 ≠ 1)
  have kept := (start.trans prep).trans (stat_keeps .entry _ o.prior state slots (by omega) (by omega))
  exact ⟨(congrFun (select_mem s o) i).trans kept.frame, kept.before⟩

private theorem dir_not_site (s : St) (r : Reply) : ¬ StageSite (sys (dirArgs s) r) := by
  rintro (h|h)
  · exact (by decide : 268843456 ≠ 268859456) h.2
  · exact (by decide : 257 ≠ 5) h

private theorem prior_not_site (s : St) (r : Reply) {e : Event}
    (he : e ∈ Stat.events .entry s r) (cmd : e.command = 4) : ¬ StageSite e := by
  rw [Stat.events, List.mem_cons] at he
  rcases he with rfl | he
  · have op : (sys (Stat.prepare .entry s) r).before 9980 = 262 := by
      change (Stat.prepare .entry s).mem 9980 = 262
      rw [Stat.entry_mem]; rfl
    rw [StageSite, op]
    rintro (h|h)
    · exact (by decide : 262 ≠ 257) h.1
    · exact (by decide : 262 ≠ 5) h
  split at he
  · obtain rfl := List.mem_singleton.mp he
    exact False.elim ((by decide : 6 ≠ 4) cmd)
  · contradiction

structure CheckPost (s : St) (o : OpenReplies) (t : St) (es : List Event) : Prop where
  reg : ∀ i, Retained i → t.regs i = s.regs i
  keeps : Frame s t es
  parent : t.regs R.parent = o.directory.rc
  error : t.mem 50007 = 6
  saved : Naming s o → (t.regs R.prior = if o.prior.regular then 1 else 0) ∧
    (o.prior.regular = true → t.regs R.dev = o.prior.fields.id.1 ∧ t.regs R.ino = o.prior.fields.id.2)
  earlier : ∀ e ∈ es, e.command = 4 → ¬ StageSite e

private theorem check_post (s : St) (o : OpenReplies) :
    CheckPost s o (selected s o) (sys (dirArgs s) o.directory :: Stat.events .entry (lookup s o.directory) o.prior) := by
  refine ⟨?_,select_frame s o,select_reg s o R.parent (by decide),?_,select_saved s o,?_⟩
  · intro i live
    exact (select_reg s o i (Nat.le_trans live.bound (by decide))).trans (pinned_reg s _ i live)
  · rw [select_mem, observed, Stat.frame _ _ _ (by decide) (by decide) (by decide) (by decide)]
    rfl
  · intro e he cmd
    rcases List.mem_cons.mp he with rfl | he
    · exact dir_not_site _ _
    · exact prior_not_site _ _ he cmd

/-- Refuse an out-of-range directory descriptor, then dispatch on the
actual stat observation and the mode if a regular entry was seen. -/
theorem check_run (s : St) (o : OpenReplies) (writing : 2 < s.regs R.mode)
    (cwd : s.regs R.parent = LinuxMetadata.atCwd) :
    ∃ t es, Run B.directory s (if Naming s o then B.stage_name else target s o) t es ∧
      Records es (checkActions o) ∧ CheckPost s o t es := by
  by_cases bad : o.directory.rc > 2147483647
  · have stop : ¬ Naming s o := fun h => Nat.not_le_of_gt bad h.1
    rw [ite_eq_right stop, target, ite_eq_left bad, checkActions, ite_eq_left bad]
    refine ⟨_,_,dir_reject s o.directory bad, .single (dir_record s o.directory cwd),
      pinned_reg _ _, dir_frame _ _, rfl, rfl, fun h => False.elim (stop h), ?_⟩
    intro e he _; rw [List.mem_singleton.mp he]; exact dir_not_site _ _
  have cut : (if Naming s o then B.stage_name else target s o) =
      (if proceed (s.regs R.mode) o.prior then B.stage_name else B.close_parent) := by
    simp only [target, ite_eq_right bad, Naming, and_iff_right (Nat.le_of_not_gt bad)]
    split <;> rfl
  have nofollow : (lookup s o.directory).regs R.mode ≠ 1 :=
    (show s.regs R.mode ≠ 1 by omega)
  rw [cut, checkActions, ite_eq_right bad]
  have beginPath := (dir_accept s o.directory bad).trans (Stat.run .entry (lookup s o.directory) o.prior)
  exact ⟨_,_, beginPath.thenSilent (select_run s o),
    .cons (dir_record s o.directory cwd) (Stat.target_records _ o.prior nofollow rfl), check_post s o⟩

end FormLang.Stage2.HostedFile.Open
