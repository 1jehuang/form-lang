import FormLang.Stage2.HostedFileReadIO

/-!
# Slot 20: from input lookup to halt

The computed trace writes the caller range only after the close check and
only for a positive measured count. The final three stores at `success`
update the report, not the original request or the transferred cells.
`run` requires only the dispatch invariants and raw bounded replies.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort
open HostPath (cells)

variable {s u v t : St} {o : ReadReplies} {es fs : List Event}

theorem ok_accepted (hit : ok s o = true) : accepted s o = true := by
  simp only [ok, Bool.and_eq_true] at hit
  exact (reached_iff.mp hit.1.1).1

theorem error_iff : error s o = 0 ↔ ok s o = true := by
  constructor
  · intro zero
    unfold error at zero
    repeat' first | assumption | contradiction | split at zero
  · intro hit
    obtain ⟨reg, within, fit, valid, file, id, _⟩ := ok_iff.mp hit
    have same : identified o = true := by simp [identified, file, id]
    rw [error, ite_eq_left reg, ite_eq_right (Nat.not_lt.mpr within), ite_eq_left fit,
      ite_eq_left ⟨valid, same⟩, ite_eq_left hit]

private def unpackArgs (u : St) : St :=
  store (store (store (store u 9995 (u.regs R.data)) 9996 10000000) 9997 (u.regs R.count))
    9998 (u.regs R.width)

private theorem args_frame (u : St) {i : Nat} (slots : i < 9980 ∨ 9999 < i) :
    (unpackArgs u).mem i = u.mem i := by
  have off : ∀ j, 9995 ≤ j → j ≤ 9998 → i ≠ j := by omega
  simp [unpackArgs, store, Isa.upd, off]

private theorem unpack_run (u : St) : Run B.unpack_data u B.success
    (serve (unpackArgs u) (transfer (unpackArgs u) 6).after) [transfer (unpackArgs u) 6] := by
  refine .slot (.slot (.slot (.slot ?_)))
  exact .unpack (.jump .refl)

private structure Output (s : St) (o : ReadReplies) (v : St) (fs : List Event) : Prop where
  steps : Run B.input s B.success v fs
  records : Records fs (actions s o)
  ready : Ready s o v
  missing : v.mem 50008 = if o.entry.rc = Stat.enoent then 1 else 0
  command : ∀ {i}, Protected i → ∀ e ∈ fs, e.before i = s.mem i
  frame : ∀ {i}, Protected i → (i < s.regs R.data ∨ s.regs R.data + count s o ≤ i) → v.mem i = s.mem i
  cells : HostPath.cells v.mem (s.regs R.data) (count s o) =
    HostPacking.unpack (s.regs R.width) (bytes o.input.words 10000000 o.entry.fields.size) (count s o)

private theorem unpack (p : Prefix s o u es) (hit : ok s o = true) (nz : count s o ≠ 0) :
    ∃ v fs, Output s o v fs := by
  obtain ⟨_, width, lo, hi, size⟩ := bounds (ok_accepted hit)
  let a := unpackArgs u
  let e := transfer a 6
  have h := p.ready hit
  have args : Slots a (s.regs R.data) 10000000 (count s o) (s.regs R.width) :=
    ⟨h.data, rfl, h.count, h.width⟩
  have allowed : Allowed e := .unpack args (by omega) (by decide) (by omega) (by omega)
    (Nat.pos_of_ne_zero nz) (.inl hi) width
  have off {i : Nat} (slots : i < 9980 ∨ 9999 < i)
      (away : i < s.regs R.data ∨ s.regs R.data + count s o ≤ i) : e.after i = u.mem i :=
    (args.unpack_frame (by decide) (by omega) away).trans (args_frame u slots)
  have path := p.block.steps
  rw [finish, ite_eq_left hit, ite_eq_right nz] at path
  refine ⟨_, _, path.trans (unpack_run u), ?_, h.copy (fun _ _ _ => rfl),
    (off (by decide) (.inl (by omega))).trans p.missing, ?_, ?_, ?_⟩
  · rw [actions, ite_eq_left ⟨hit, nz⟩]
    exact p.block.records.append (.single (.unpack args allowed))
  · intro i prot ev mem
    rcases List.mem_append.mp mem with prior | last
    · exact (p.block.keeps prot).before ev prior
    · cases List.mem_singleton.mp last
      have slots := prot.slots
      have before : e.before i = u.mem i :=
        (ite_eq_right (show i ≠ 9999 by omega)).trans (args_frame u slots)
      exact before.trans (p.block.keeps prot).frame
  · intro i prot away; exact (off prot.slots away).trans (p.block.keeps prot).frame
  · have same : bytes a.mem 10000000 o.entry.fields.size = bytes u.mem 10000000 o.entry.fields.size :=
      bytes_eq (fun _ _ => args_frame u (.inr (by omega)))
    change cells (transfer a 6).after _ _ = _
    rw [args.unpack_cells (by decide), ← size, same, p.payload hit]

private theorem output (p : Prefix s o u es) (hit : ok s o = true) : ∃ v fs, Output s o v fs := by
  by_cases empty : count s o = 0
  · have path := p.block.steps
    rw [finish, ite_eq_left hit, ite_eq_left empty] at path
    refine ⟨u, es, path, ?_, p.ready hit, p.missing, fun h => (p.block.keeps h).before,
      fun h _ => (p.block.keeps h).frame, ?_⟩
    · simp only [actions, empty, ne_eq, not_true_eq_false, and_false, ite_false, List.append_nil]
      exact p.block.records
    · rw [empty]; rfl
  exact unpack p hit empty

private def success (v : St) := store (store (store v 50006 (v.regs R.size)) 50007 0) 50005 1

private theorem success_run (v : St) (reading : v.regs R.mode = 1 ∨ v.regs R.mode = 2) :
    Run B.success v B.halt (success v) [] :=
  .slot (.slot (.slot (.yes (decide_eq_true (show v.regs R.mode ≤ 2 by omega)) .refl)))

private theorem success_frame (v : St) {i : Nat} (p : i ≠ 50005) (a : i ≠ 50006) (d : i ≠ 50007) :
    (success v).mem i = v.mem i := by simp [success, store, Isa.upd, p, a, d]

private theorem Output.post (x : Output s o v fs) (hit : ok s o = true) : Post s o (success v) fs := by
  refine ⟨?_, ?_, ?_, x.missing, x.command, ?_, ?_⟩
  · rw [ite_eq_left hit]; rfl
  · rw [ite_eq_left hit]; exact x.ready.size
  · rw [error_iff.mpr hit]; rfl
  · intro i h p a off
    exact (success_frame _ p a h.diag).trans (x.frame h (off.resolve_left (by simp [hit])))
  · intro _
    have lo := (bounds (ok_accepted hit)).2.2.1
    refine Eq.trans (cells_eq ?_) x.cells
    intro i _; exact success_frame _ (by omega) (by omega) (by omega)

private theorem reject (p : Prefix s o u es) (bad : ok s o = false)
    (zero : s.mem 50005 = 0 ∧ s.mem 50006 = 0) :
    Run B.input s B.halt u es ∧ Records es (actions s o) ∧ Post s o u es := by
  have path := p.block.steps
  rw [finish, bad, ite_eq_right (by decide)] at path
  refine ⟨path, ?_, ?_, ?_, p.failed bad, p.missing, fun h => (p.block.keeps h).before,
    fun h _ _ _ => (p.block.keeps h).frame, by simp [bad]⟩
  · simp only [actions, bad, Bool.false_eq_true, false_and, ite_false, List.append_nil]
    exact p.block.records
  · rw [bad, ite_eq_right (by decide)]
    exact (p.block.keeps (by constructor <;> decide)).frame.trans zero.1
  · rw [bad, ite_eq_right (by decide)]
    exact (p.block.keeps (by constructor <;> decide)).frame.trans zero.2

/-- Checked source execution for *all* bounded packets, including short,
long and failed reads, failed closes and a zero-size descriptor. -/
theorem run (s : St) (o : ReadReplies) (mode : 1 ≤ s.regs R.mode) (reading : s.regs R.mode ≤ 2)
    (cwd : s.regs R.parent = LinuxMetadata.atCwd) (cap : s.regs R.size ≤ 8388608)
    (width : HostPacking.Width (s.regs R.width))
    (zero : s.mem 50005 = 0 ∧ s.mem 50006 = 0 ∧ s.mem 50008 = 0) :
    ∃ t es, Run B.input s B.halt t es ∧ Records es (actions s o) ∧ Post s o t es := by
  obtain ⟨_, _, first⟩ := entry s o reading cwd cap width zero.2.2
  obtain ⟨u, es, p⟩ := first.toPrefix
  cases hit : ok s o with
  | false => exact ⟨u, es, reject p hit ⟨zero.1, zero.2.1⟩⟩
  | true =>
    obtain ⟨v, fs, x⟩ := output p hit
    have modes : v.regs R.mode = 1 ∨ v.regs R.mode = 2 := by rw [x.ready.mode]; omega
    exact ⟨_, _, x.steps.thenSilent (success_run v modes), x.records, x.post hit⟩

/-- Even without an OS interpretation, a successful result repacks to
exactly the observed bytes. The last partial qword needs no padding. -/
theorem Post.packed (h : Post s o t es) (pass : t.mem 50005 = 1) :
    HostPacking.pack (s.regs R.width) (HostPath.cells t.mem (s.regs R.data) (count s o)) =
      some (bytes o.input.words 10000000 o.entry.fields.size) := by
  have hit := h.pass_iff.mp pass
  obtain ⟨_, width, _, _, size⟩ := bounds (ok_accepted hit)
  rw [h.cells hit]
  exact HostPacking.pack_unpack width ((bytes_length ..).trans size)

end FormLang.Stage2.HostedFile.Read
