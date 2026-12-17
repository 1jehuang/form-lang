import FormLang.Stage2.HostedFileStatSteps
import FormLang.Stage2.HostedFileActions

/-!
# Slot 20: file stat dialogue and continuations

The kernel supplies `Reply`, not a branch, file kind, unpack result or
caller status. Its words describe the stat window after the call, even if
the call failed. The code uses those fields only on a zero result. The
claim here is about the checked source and its exact port trace. Whether
the reply describes an actual filesystem is a separate OS contract.
-/
namespace FormLang.Stage2.HostedFile.Stat
open HostPort

def answered (k : Kind) (s : St) (r : Reply) : St :=
  serve (prepare k s) (sys (prepare k s) r).after

def events (k : Kind) (s : St) (r : Reply) : List Event :=
  sys (prepare k s) r :: if r.rc = 0 then [transfer (modeArgs (answered k s r)) 6] else []

def out (k : Kind) (s : St) (r : Reply) : St :=
  let u := answered k s r
  finish u (transfer (modeArgs u) 6).after

def target (s : St) (r : Reply) : Cursor :=
  dispatch (s.regs R.state) (s.regs R.prior) r.rc r.regular

theorem mode_slots (s : St) : Slots (modeArgs s) 55000 54003 1 4 := ⟨rfl, rfl, rfl, rfl⟩

private theorem mode_result (k : Kind) (s : St) (r : Reply) :
    (transfer (modeArgs (answered k s r)) 6).after 55000 = r.fields.mode := by
  have args := mode_slots (answered k s r)
  rw [unpack_mode args.dst_eq args.src_eq args.count_eq args.width_eq]
  change (sys (prepare k s) r).after 54003 % 2^32 = r.words 54003 % 2^32
  rw [sys_stat r (prepare_op k s) (by decide) (by decide)]

/-- All three entry points, every caller state and every bounded reply.
The equality with `LinuxMetadata.regular` includes the low-32-bit extraction
from the actual stat command and the half-open bounds on the mode. -/
theorem run (k : Kind) (s : St) (r : Reply) :
    Run (start k) s (target s r) (out k s r) (events k s r) := by
  let m := (transfer (modeArgs (answered k s r)) 6).after
  have guard : decide (r.rc = 0 ∧ 32768 ≤ m 55000 ∧ m 55000 < 36864) = r.regular := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Reply.regular, LinuxMetadata.regular_iff,
      show m 55000 = _ from mode_result k s r]
  have path := raw k s (sys (prepare k s) r).after m
  rw [sys_rc, guard] at path
  exact path

/-! ## Actions and their actual arguments -/

theorem events_ok (k : Kind) (s : St) (r : Reply) (ok : r.rc = 0) :
    events k s r = [sys (prepare k s) r, transfer (modeArgs (answered k s r)) 6] := by
  rw [events, ite_eq_left ok]

theorem events_error (k : Kind) (s : St) (r : Reply) (err : r.rc ≠ 0) :
    events k s r = [sys (prepare k s) r] := by rw [events, ite_eq_right err]

private theorem mode_allowed (s : St) : Allowed (transfer (modeArgs s) 6) :=
  .unpack (mode_slots s) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

theorem allowed (k : Kind) (s : St) (r : Reply) : Returned (events k s r) := by
  refine .cons (.sys _ _) ?_
  split
  · exact .single (mode_allowed _)
  · exact .nil

theorem records (k : Kind) (s : St) (r : Reply) (site : LinuxMetadata.Site)
    (args : call (prepare k s).mem = LinuxMetadata.call (prepare k s).mem site) :
    Records (events k s r) (statActions site r) := by
  refine .cons (.meta _ _ _ args) ?_
  split
  · exact .single (.unpack (mode_slots _) (mode_allowed _))
  · exact .nil

theorem descriptor_call (s : St) : call (prepare .descriptor s).mem =
    LinuxMetadata.call (prepare .descriptor s).mem (.descriptor (s.regs R.fd)) := rfl

private theorem entry_call (s : St) : call (prepare .entry s).mem =
    ⟨262, s.regs R.parent, s.mem 9982, LinuxPort.addr 54000, if s.regs R.mode = 1 then 0 else 256,
      (prepare .entry s).mem 9985, (prepare .entry s).mem 9986⟩ := by
  rw [entry_mem]; rfl

theorem input_call (s : St) (cwd : s.regs R.parent = LinuxMetadata.atCwd)
    (path : s.mem 9982 = 268843456) : call (prepare .entry s).mem =
    LinuxMetadata.call (prepare .entry s).mem (.input (decide (s.regs R.mode = 1))) := by
  simp only [entry_call, cwd, path, LinuxMetadata.call, decide_eq_true_eq]
  rfl

theorem target_call (s : St) (nofollow : s.regs R.mode ≠ 1) (path : s.mem 9982 = 268851456) :
    call (prepare .entry s).mem = LinuxMetadata.call (prepare .entry s).mem (.target (s.regs R.parent)) := by
  rw [entry_call, path, ite_eq_right nofollow]; rfl

theorem sibling_call (s : St) (nofollow : s.regs R.mode ≠ 1) : call (prepare .inspect s).mem =
    LinuxMetadata.call (prepare .inspect s).mem (.sibling (s.regs R.parent)) := by
  have h := entry_call (store s 9982 268859456)
  rw [ite_eq_right (show (store s 9982 268859456).regs R.mode ≠ 1 from nofollow)] at h
  exact h

theorem descriptor_records (s : St) (r : Reply) :
    Records (events .descriptor s r) (statActions (.descriptor (s.regs R.fd)) r) :=
  records _ _ _ _ (descriptor_call s)

theorem input_records (s : St) (r : Reply) (cwd : s.regs R.parent = LinuxMetadata.atCwd)
    (path : s.mem 9982 = 268843456) :
    Records (events .entry s r) (statActions (.input (decide (s.regs R.mode = 1))) r) :=
  records _ _ _ _ (input_call s cwd path)

theorem target_records (s : St) (r : Reply) (nofollow : s.regs R.mode ≠ 1)
    (path : s.mem 9982 = 268851456) :
    Records (events .entry s r) (statActions (.target (s.regs R.parent)) r) :=
  records _ _ _ _ (target_call s nofollow path)

theorem sibling_records (s : St) (r : Reply) (nofollow : s.regs R.mode ≠ 1) :
    Records (events .inspect s r) (statActions (.sibling (s.regs R.parent)) r) :=
  records _ _ _ _ (sibling_call s nofollow)

/-! ## Memory and register frame -/

private theorem answered_regs (k : Kind) (s : St) (r : Reply) :
    (answered k s r).regs = s.regs := prepare_regs k s

private theorem answered_rc (k : Kind) (s : St) (r : Reply) :
    (answered k s r).mem 9987 = r.rc := sys_rc (prepare k s) r

@[simp] theorem regs (k : Kind) (s : St) (r : Reply) : (out k s r).regs = s.regs := by
  simp only [out, finish]
  split
  · exact answered_regs k s r
  · split <;> exact answered_regs k s r

private theorem mode_frame (s : St) {i : Nat} (slots : i < 9995 ∨ 9999 < i) (md : i ≠ 55000) :
    (transfer (modeArgs s) 6).after i = s.mem i := by
  rw [(mode_slots s).unpack_frame (by decide) (by omega) (by omega)]
  have other : ∀ a, 9995 ≤ a → a ≤ 9998 → i ≠ a := by omega
  simp [modeArgs, store, Isa.upd, other]

private theorem word (k : Kind) (s : St) (r : Reply) {i : Nat}
    (slots : i < 9995 ∨ 9999 < i) (md : i ≠ 55000) :
    (out k s r).mem i = if i = 50008 ∧ s.regs R.state = 1 ∧ r.rc = enoent then 1
      else (sys (prepare k s) r).after i := by
  simp only [out, finish, answered_rc, answered_regs]
  by_cases ok : r.rc = 0
  · rw [ite_eq_left ok, ite_eq_right (fun h => (show 0 ≠ enoent by decide) (ok.symm.trans h.2.2))]
    exact mode_frame _ slots md
  rw [ite_eq_right ok]
  split
  · rename_i mark
    simp only [mark, and_true, store, Isa.upd]; rfl
  · rename_i unmarked
    rw [ite_eq_right (fun h => unmarked h.2)]; rfl

theorem frame (k : Kind) (s : St) (r : Reply) {i : Nat}
    (slots : i < 9980 ∨ 9999 < i) (stat : i < 54000 ∨ 54017 < i)
    (md : i ≠ 55000) (flag : i ≠ 50008) : (out k s r).mem i = s.mem i := by
  rw [word k s r (by omega) md, ite_eq_right (fun h => flag h.1),
    sys_stat_frame r (prepare_op k s) (by omega) (by omega) (by omega), prepare_frame k s (by omega)]

/-- The same caller frame holds at each command boundary, including the
optional mode unpack between a successful stat and its continuation. -/
theorem before_frame (k : Kind) (s : St) (r : Reply) {e : Event} (he : e ∈ events k s r)
    {i : Nat} (slots : i < 9980 ∨ 9999 < i) (stat : i < 54000 ∨ 54017 < i)
    (md : i ≠ 55000) (flag : i ≠ 50008) : e.before i = s.mem i := by
  rw [events, List.mem_cons] at he
  rcases he with rfl | he
  · change Isa.upd (prepare k s).mem 9999 4 i = _
    rw [Isa.upd, ite_eq_right (by omega), prepare_frame k s (by omega)]
  split at he
  · rename_i ok
    obtain rfl := List.mem_singleton.mp he
    have kept := frame k s r slots stat md flag
    simp only [out, finish, answered_rc, ite_eq_left ok] at kept
    change (transfer (modeArgs (answered k s r)) 6).after i = s.mem i at kept
    have args := mode_slots (answered k s r)
    rw [unpack_mode args.dst_eq args.src_eq args.count_eq args.width_eq,
      Isa.upd, ite_eq_right md] at kept
    exact kept
  · contradiction

theorem stat_word (k : Kind) (s : St) (r : Reply) {i : Nat} (lo : 54000 ≤ i) (hi : i < 54018) :
    (out k s r).mem i = r.words i := by
  rw [word k s r (by omega) (by omega), ite_eq_right (by omega), sys_stat r (prepare_op k s) lo hi]

@[simp] theorem dev (k : Kind) (s : St) (r : Reply) : (out k s r).mem 54000 = r.fields.id.1 :=
  stat_word k s r (by decide) (by decide)

@[simp] theorem ino (k : Kind) (s : St) (r : Reply) : (out k s r).mem 54001 = r.fields.id.2 :=
  stat_word k s r (by decide) (by decide)

@[simp] theorem size (k : Kind) (s : St) (r : Reply) : (out k s r).mem 54006 = r.fields.size :=
  stat_word k s r (by decide) (by decide)

@[simp] theorem rc (k : Kind) (s : St) (r : Reply) : (out k s r).mem 9987 = r.rc := by
  rw [word k s r (by decide) (by decide), ite_eq_right (by omega), sys_rc]

theorem mode (k : Kind) (s : St) (r : Reply) (ok : r.rc = 0) :
    (out k s r).mem 55000 = r.fields.mode := by
  simp only [out, finish, answered_rc, ite_eq_left ok]
  exact mode_result k s r

theorem mode_error (k : Kind) (s : St) (r : Reply) (err : r.rc ≠ 0) :
    (out k s r).mem 55000 = s.mem 55000 := by
  have kept : (answered k s r).mem 55000 = s.mem 55000 :=
    (sys_stat_frame (i := 55000) r (prepare_op k s) (by decide) (by decide) (by decide)).trans
      (prepare_frame k s (by decide))
  simp only [out, finish, answered_rc, ite_eq_right err]
  split <;> exact kept

/-- The lone shared write outside the ABI area is specifically first-lookup
ENOENT. A failed fstat or later disappearance cannot create this flag. -/
theorem missing (k : Kind) (s : St) (r : Reply) : (out k s r).mem 50008 =
    if s.regs R.state = 1 ∧ r.rc = enoent then 1 else s.mem 50008 := by
  rw [word k s r (by decide) (by decide),
    sys_stat_frame r (prepare_op k s) (by decide) (by decide) (by decide),
    prepare_frame k s (by decide)]
  simp

/-! ## The eight caller continuations -/

theorem target_one (s : St) (r : Reply) (h : s.regs R.state = 1) :
    target s r = if r.regular then B.input_entry else B.halt := by
  simp [target, dispatch, h, accepted, rejected, absent]

theorem target_two (s : St) (r : Reply) (h : s.regs R.state = 2) :
    target s r = if r.regular then B.input_fd else B.read_error := by
  simp [target, dispatch, h, accepted, rejected, absent]

theorem target_three (s : St) (r : Reply) (h : s.regs R.state = 3) :
    target s r = if r.regular then B.old_entry else
      if r.rc = enoent then B.stage_name else B.close_parent := by
  rw [target, h]; rfl

theorem target_four (s : St) (r : Reply) (h : s.regs R.state = 4) :
    target s r = if r.regular then B.stage_fd else B.abort_stage := by
  simp [target, dispatch, h, accepted, rejected, absent]

theorem target_five (s : St) (r : Reply) (h : s.regs R.state = 5) :
    target s r = if r.regular then B.readback else B.abort_stage := by
  simp [target, dispatch, h, accepted, rejected, absent]

theorem target_six (s : St) (r : Reply) (h : s.regs R.state = 6) :
    target s r = if r.regular then B.stage_entry else B.cleanup := by
  simp [target, dispatch, h, accepted, rejected, absent]

theorem target_seven (s : St) (r : Reply) (h : s.regs R.state = 7) :
    target s r = if r.regular then B.recheck else
      if r.rc = enoent ∧ s.regs R.prior = 0 then B.rename else B.cleanup := by
  by_cases miss : r.rc = enoent <;>
    simp [target, dispatch, h, accepted, rejected, absent, miss]

theorem target_eight (s : St) (r : Reply) (h : s.regs R.state = 8) :
    target s r = if r.regular then B.stage_entry else B.close_parent := by
  simp [target, dispatch, h, accepted, rejected, absent]

end FormLang.Stage2.HostedFile.Stat
