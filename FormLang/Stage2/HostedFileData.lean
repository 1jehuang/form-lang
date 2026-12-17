import FormLang.Stage2.HostedFileDataNarrow
import FormLang.Stage2.HostedFileDataPackets
import FormLang.Stage2.HostedFileOpenCheck

/-!
# Slot 20: validation, staged write and exact readback

`Data.narrow` goes from the measured data span to the directory open or
halt. `Data.run` starts after the original descriptor stat and stops at
the normal close or abort. On the latter cut, the stage identity always
comes from the original descriptor, never from a later stat or reply.

These are source paths and actual port records. They establish what was
requested and checked, not that the kernel faithfully implemented a write,
returned stable metadata, or provided durable or atomic publication.
-/
namespace FormLang.Stage2.HostedFile.Data
open HostPort
open Stage

variable {s t u : St} {es fs : List Event} {p q : Cursor} {ops : List Action}

/-- The two diagnostic stores separate the write and readback phases.
This invariant preserves the initial identity and the input bytes through
both, not just the final register values on the successful path. -/
private structure Mark (s t : St) (es : List Event) (synced : Bool) : Prop where
  regs : ∀ i, i ≠ R.p → i ≠ R.q →
    t.regs i = (if synced then retest (initial s) else initial s).regs i
  error : t.mem 50007 = if synced then 9 else 8
  keeps : ∀ {i}, (i < 9980 ∨ 9999 < i) → i ≠ 50007 → (i < 54000 ∨ 54017 < i) →
    i ≠ 55000 → (i < 12000000 ∨ 14000000 ≤ i) → Keeps s t es i

private theorem begin_mark (s : St) : Mark s (initial s) [] false := by
  refine ⟨fun _ _ _ => rfl, rfl, ?_⟩
  intro i _ err _ _ _
  exact .silent (ite_eq_right err)

private theorem Mark.advance {synced reads : Bool} (h : Mark s t es synced)
    (next : Part p t q u fs ops reads) : Mark s u (es ++ fs) synced := by
  have diag := next.keeps (i := 50007) (by decide) (by decide) (by decide) (fun _ => by decide)
  exact ⟨fun i a b => (next.regs i a b).trans (h.regs i a b), diag.frame.trans h.error,
    fun a b c d e => (h.keeps a b c d e).trans (next.keeps a c d (fun _ => e))⟩

private theorem Mark.synced (h : Mark s t es false) : Mark s (retest t) es true := by
  refine ⟨?_,rfl,?_⟩
  · intro i a b
    change (if i = R.state then 5 else t.regs i) = if i = R.state then 5 else (initial s).regs i
    split
    · rfl
    · exact h.regs i a b
  · intro i a b c d e
    have prior := h.keeps a b c d e
    exact ⟨(ite_eq_right b).trans prior.frame, prior.before⟩

private theorem Mark.fd (h : Mark s t es true) : t.regs R.fd = s.regs R.fd :=
  h.regs R.fd (by decide) (by decide)

private theorem Mark.size (h : Mark s t es true) : t.regs R.size = s.regs R.size :=
  h.regs R.size (by decide) (by decide)

private theorem Mark.last (h : Mark s t es true) : t.regs R.last = s.regs R.last :=
  h.regs R.last (by decide) (by decide)

private theorem Mark.compare (h : Mark s t es true) (o : DataReplies)
    (room : s.regs R.last < 2000000) : same t o = same s o := by
  apply Bool.eq_iff_iff.mpr
  rw [same_iff, same_iff, h.last]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [(h.keeps (i := 10000000+i) (by omega) (by omega) (by omega) (by omega) (by omega)).frame]

/-- The stat command and the conditional mode unpack run before any size,
identity or full permission check. A later ENOENT cannot set `50008`. -/
private theorem stat_part (h : Mark s t es true) (r : Reply) :
    Part B.descriptor_stat t (if r.regular then B.readback else B.abort_stage)
      (Stat.out .descriptor t r) (Stat.events .descriptor t r)
      (statActions (.descriptor (s.regs R.fd)) r) := by
  have state : t.regs R.state = 5 := h.regs R.state (by decide) (by decide)
  have path := Stat.run .descriptor t r
  rw [Stat.target_five t r state] at path
  have records := Stat.descriptor_records t r
  rw [h.fd] at records
  have kept (i : Nat) := Open.stat_keeps .descriptor t r (by omega) (i := i)
  refine ⟨path, records, fun i _ _ => congrFun (Stat.regs .descriptor t r) i,
    fun {i} slots stat md _ => kept i slots stat md, ?_⟩
  intro i
  exact (kept (12000000+i) (by omega) (by omega) (by omega)).before

private theorem info_eq (h : Mark s t es true) (o : DataReplies) (reg : o.after.regular = true) :
    info (Stat.out .descriptor t o.after) = checked s o := by
  have rc := ((LinuxMetadata.regular_iff _ _).mp reg).1
  have dev : t.regs R.stageDev = s.mem 54000 := h.regs R.stageDev (by decide) (by decide)
  have ino : t.regs R.stageIno = s.mem 54001 := h.regs R.stageIno (by decide) (by decide)
  have mode : t.regs R.mode = s.regs R.mode := h.regs R.mode (by decide) (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [info, checked, decide_eq_true_eq, reg, true_and, Stat.regs, Stat.dev, Stat.ino,
    Stat.size, Stat.mode .descriptor t o.after rc, dev, ino, h.size, mode, Prod.ext_iff, and_assoc]

private theorem inspect (h : Mark s t es true) (o : DataReplies) :
    ∃ u, Part B.descriptor_stat t (if checked s o then B.pread else B.abort_stage) u
      (Stat.events .descriptor t o.after) (statActions (.descriptor (s.regs R.fd)) o.after) := by
  have stat := stat_part h o.after
  by_cases reg : o.after.regular = true
  · rw [ite_eq_left reg] at stat
    obtain ⟨u,path,mem,regs⟩ := readback_run (Stat.out .descriptor t o.after)
    rw [info_eq h o reg] at path
    exact ⟨u,stat.silent path mem regs⟩
  · rw [ite_eq_right reg] at stat
    have bad : checked s o ≠ true := by simp [checked, reg]
    rw [ite_eq_right bad]
    exact ⟨_,stat⟩

private def late (s : St) (o : DataReplies) : List Action :=
  statActions (.descriptor (s.regs R.fd)) o.after ++
    if checked s o then [.io .pread (s.regs R.fd) (s.regs R.size) o.pread] else []

private theorem actions_eq (s : St) (o : DataReplies) :
    actions s o = early s o ++ if wrote s o then late s o else [] := by
  simp only [actions, early, late, wrote, decide_eq_true_eq]
  by_cases w : o.write.rc = s.regs R.size
  · simp only [w, true_and, ite_true]
    by_cases c : o.chmod.rc = 0
    · simp only [c, true_and, ite_true]; rfl
    · simp only [c, false_and, ite_false, List.append_nil]
  · simp only [w, false_and, ite_false, List.append_nil]

private theorem readback_phase (h : Mark s t es true) (o : DataReplies)
    (written : wrote s o = true) (room : s.regs R.last < 2000000) :
    ∃ u fs, Part B.descriptor_stat t (target s o) u fs (late s o) (checked s o) := by
  obtain ⟨a,check⟩ := inspect h o
  simp only [target,ok_iff,written,true_and,late]
  by_cases valid : checked s o = true
  · simp only [valid,true_and,ite_true] at check ⊢
    have live := h.advance check
    obtain ⟨u,read⟩ := pread_phase a o (by rw [live.last]; exact room)
    rw [live.compare o room,live.size,live.fd] at read
    exact ⟨u,_,check.trans read⟩
  · rw [ite_eq_right valid] at check
    rw [ite_eq_right (fun h => valid h.1), ite_eq_right valid, List.append_nil,
      Bool.eq_false_iff.mpr valid]
    exact ⟨a,_,check⟩

private theorem mode_number (n : Nat) (writing : 2 < n) (mode : n ≤ 5) :
    LinuxMetadata.number (writeMode n) = n := by
  unfold writeMode
  split
  · rename_i h; exact h.symm
  split
  · rename_i h; exact h.symm
  · change 5 = n; omega

private theorem Mark.post {o : DataReplies} (h : Mark s t es (wrote s o))
    (writing : 2 < s.regs R.mode) (mode : s.regs R.mode ≤ 5) (span : Measured s)
    (readback : ∀ i, ∀ e ∈ es, e.before (12000000+i) = s.mem (12000000+i)) :
    Post s o t es := by
  refine ⟨mode_number _ writing mode, ?_, ?_, ?_, ?_, ?_, h.error, h.keeps,
    fun hit => match_bytes span (ok_iff.mp hit).2.2.2, readback⟩
  · intro i p q state created dev ino
    rw [h.regs i p q]
    split <;> simp [retest,initial,store,setReg,state,created,dev,ino]
  · rw [h.regs R.created (by decide) (by decide)]; split <;> rfl
  · rw [h.regs R.stageDev (by decide) (by decide)]; split <;> rfl
  · rw [h.regs R.stageIno (by decide) (by decide)]; split <;> rfl
  · rw [h.regs R.state (by decide) (by decide)]; split <;> rfl

/-- All returned packets, including short writes and reads, changed inode,
wrong size or permissions, and mismatched data or padding. No success flag,
caller status or continuation is an argument to the theorem. -/
theorem run (s : St) (o : DataReplies) (writing : 2 < s.regs R.mode)
    (mode : s.regs R.mode ≤ 5) (span : Measured s) :
    ∃ t es, Run B.stage_fd s (target s o) t es ∧ Records es (actions s o) ∧ Post s o t es := by
  obtain ⟨t,es,first⟩ := write_phase (initial s) o
  change Part B.write (initial s) (if wrote s o then B.synced else B.abort_stage) t es (early s o) at first
  have mark : Mark s t es false := (begin_mark s).advance first
  have path := (initial_run s).trans first.run
  have buffer (i : Nat) : Keeps s t es (12000000+i) := by
    have start : (initial s).mem (12000000+i) = s.mem (12000000+i) := ite_eq_right (by omega)
    exact (Keeps.silent start).trans (first.buffer i)
  rw [actions_eq]
  by_cases written : wrote s o = true
  · rw [ite_eq_left written] at path ⊢
    obtain ⟨u,fs,rest⟩ := readback_phase mark.synced o written (HostPacking.measure_room span).2
    refine ⟨u,es ++ fs,(path.thenSilent (retest_run t)).trans rest.run,
      first.records.append rest.records, Mark.post ?_ writing mode span ?_⟩
    · rw [written]
      exact mark.synced.advance rest
    · intro i e he
      rcases List.mem_append.mp he with before | after
      · exact (buffer i).before e before
      · have reset : (retest t).mem (12000000+i) = t.mem (12000000+i) := ite_eq_right (by omega)
        exact (rest.readback i e after).trans (reset.trans (buffer i).frame)
  · rw [ite_eq_right written] at path ⊢
    rw [List.append_nil,target,ite_eq_right (fun hit => written (ok_iff.mp hit).1)]
    refine ⟨t,es,path,first.records,Mark.post ?_ writing mode span (fun i => (buffer i).before)⟩
    rw [Bool.eq_false_iff.mpr written]
    exact mark

end FormLang.Stage2.HostedFile.Data
