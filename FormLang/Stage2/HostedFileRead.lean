import FormLang.Stage2.HostedFileReadResult

/-!
# Slot 20: interpreting the checked caller result

`Read.run` derives the full input path, report and command trace for all
bounded packets. This layer adds an explicit OS interpretation. It does
not infer stable contents from a stat or assume a successful guard. Only
regular lookup pairs need a file observation, and only a reached probe
needs returned-byte semantics. Command 6 and the preservation of the
private read buffer across close are already proved on the source path.
-/
namespace FormLang.Stage2.HostedFile.Read
open HostPort
open LinuxFile (probe returned)

/-- What the caller sees, using only the original request registers and
returned RAM. No count, flag or byte is read from the reply oracle here. -/
def result (s t : St) : Option (List Nat) :=
  if t.mem 50005 = 1 then
    some (HostPath.cells t.mem (s.regs R.data) (t.mem 50006 / s.regs R.width))
  else none

/-- Both metadata observations exist. Neither their identities nor their
lengths are required to agree. -/
def observed (s : St) (o : ReadReplies) : Bool :=
  accepted s o && decide (o.openRead.rc ≤ 2147483647) && o.descriptor.regular

structure Metadata (o : ReadReplies) (f : HostFile.Read) : Prop where
  entry : f.entry = o.entry.fields.id
  descriptor : f.descriptor = o.descriptor.fields.id
  size : f.size = o.entry.fields.size
  length : f.contents.length = o.descriptor.fields.size

/-- A stable descriptor at offset zero can deliver a prefix limited by
`f.limit` or any Linux errno. `f.closed` describes only the close result. -/
structure Receipt (o : ReadReplies) (f : HostFile.Read) (err : Option (Fin 4095)) : Prop where
  count : o.input.rc = returned err (probe f).length
  copied : err = none → bytes o.input.words 10000000 (probe f).length = probe f
  closed : (o.close.rc == 0) = f.closed

structure OS (s : St) (o : ReadReplies) (f : HostFile.Read) (err : Option (Fin 4095)) : Prop where
  stat : observed s o = true → Metadata o f
  input : reached s o = true → Receipt o f err

variable {s t : St} {o : ReadReplies} {es : List Event} {f : HostFile.Read} {err : Option (Fin 4095)}

theorem Post.report_eq (h : Post s o t es) : report t.mem =
    if ok s o then Report.success o.entry.fields.size
    else ⟨0, 0, Read.error s o, if o.entry.rc = Stat.enoent then 1 else 0⟩ := by
  rw [report, h.pass, h.actual, h.error, h.missing]
  cases hit : ok s o with
  | false => rfl
  | true =>
    have reg := (ok_iff.mp hit).1
    have rc := (LinuxMetadata.regular_iff _ _).mp reg
    rw [error_iff.mpr hit, rc.1]; rfl

theorem Post.absent (h : Post s o t es) (missing : t.mem 50008 = 1) :
    t.mem 50005 = 0 ∧ t.mem 50006 = 0 ∧ t.mem 50007 = 4 := by
  have rc := h.missing_iff.mp missing
  have bad : o.entry.regular = false := by simp [Reply.regular, LinuxMetadata.regular, rc, Stat.enoent]
  have miss : ok s o = false := by simp [ok, reached, accepted, bad]
  simp [h.pass, h.actual, h.error, miss, Read.error, bad]

theorem Post.count_eq (h : Post s o t es) (pass : t.mem 50005 = 1) :
    t.mem 50006 / s.regs R.width = count s o := by
  have hit := h.pass_iff.mp pass
  obtain ⟨_, width, _, _, size⟩ := bounds (ok_accepted hit)
  rw [h.actual, ite_eq_left hit, size, Nat.mul_div_cancel_left _ width.pos]

theorem Post.result_eq (h : Post s o t es) : result s t = if ok s o then
    some (HostPacking.unpack (s.regs R.width) (bytes o.input.words 10000000 o.entry.fields.size) (count s o))
    else none := by
  by_cases pass : t.mem 50005 = 1
  · have hit := h.pass_iff.mp pass
    rw [result, ite_eq_left pass, ite_eq_left hit, h.count_eq pass, h.cells hit]
  rw [result, ite_eq_right pass, ite_eq_right (fun hit => pass (h.pass_iff.mpr hit))]

private theorem reached_observed (got : reached s o = true) : observed s o = true := by
  simp only [reached, checked, identified, Bool.and_eq_true] at got
  simp only [observed, Bool.and_eq_true]
  exact ⟨got.1, got.2.1.1⟩

private theorem Metadata.read (md : Metadata o f) (seen : observed s o = true)
    (cap : s.regs R.size ≤ 8388608) :
    HostFile.read (s.regs R.data) (s.regs R.size) (s.regs R.width) f =
      if reached s o ∧ (probe f).length = f.size ∧ f.closed then
        some (HostPacking.unpack (s.regs R.width) (probe f) (count s o)) else none := by
  simp only [observed, Bool.and_eq_true, decide_eq_true_eq] at seen
  obtain ⟨_, small, fit⟩ := accepted_iff.mp seen.1.1
  obtain ⟨a, eq⟩ := Option.isSome_iff_exists.mp fit
  have allowed : ¬(s.regs R.size > 8388608 ∨ f.size > s.regs R.size) := by rw [md.size]; omega
  have measured : HostPacking.measure (s.regs R.data) f.size (s.regs R.width) = some a := by
    rw [md.size]; exact eq
  have same : reached s o = true ↔ f.descriptor = f.entry ∧ f.contents.length = f.size := by
    simp only [reached_iff, checked, identified, Bool.and_eq_true, decide_eq_true_eq,
      seen.1.1, seen.1.2, seen.2, true_and, md.entry, md.descriptor, md.size, md.length]
  have buf : f.contents.take (min (f.size + 1) f.limit) = probe f := rfl
  simp only [HostFile.read, ite_eq_right allowed, Option.bind_eq_bind, measured, Option.bind_some,
    buf, count, eq, Option.getD_some, same]
  split
  · rename_i mismatch
    rw [ite_eq_right (by intro h; exact mismatch.elim (· h.1.1) (· h.1.2))]
  · rename_i stable
    simp at stable
    simp only [stable.1, stable.2, true_and]

private theorem Receipt.full (r : Receipt o f err) (md : Metadata o f) (got : reached s o = true) :
    ok s o = true ↔ err = none ∧ (probe f).length = f.size ∧ f.closed = true := by
  have cap := (bounds (reached_iff.mp got).1).1
  have close : o.close.rc = 0 ↔ f.closed = true := by rw [← r.closed, beq_iff_eq]
  simp only [ok, Bool.and_eq_true, got, true_and, decide_eq_true_eq, r.count,
    LinuxFile.returned_exact cap, close, md.size, and_assoc]

/-- The actual final status and cells refine `HostFile.read`. Missing or
nonregular metadata, an invalid fd and a transport error mean no file
result. A changed identity, changed size, short read or failed close is
rejected by the *same* file observation, not by an assumed success flag. -/
theorem Post.refines (h : Post s o t es) (cap : s.regs R.size ≤ 8388608) (os : OS s o f err) :
    result s t = if observed s o ∧ err = none then
      HostFile.read (s.regs R.data) (s.regs R.size) (s.regs R.width) f else none := by
  rw [h.result_eq]
  by_cases got : reached s o = true
  · have seen := reached_observed got
    have md := os.stat seen
    have r := os.input got
    rw [md.read seen cap]
    simp only [seen, got, true_and, r.full md got]
    by_cases clean : err = none
    · simp only [clean, true_and, ite_true]
      split
      · rename_i success
        have data := r.copied clean
        rw [success.1, md.size] at data
        rw [data]
      · rfl
    · simp [clean]
  have miss : ok s o = false := by simp [ok, Bool.eq_false_iff.mpr got]
  rw [miss, ite_eq_right (by decide)]
  split
  · rename_i present
    rw [(os.stat present.1).read present.1 cap, ite_eq_right (fun h => got h.1)]
  · rfl

/-- In particular even a successful zero-byte read excludes every errno.
The transferred cells encode all descriptor contents, not just a prefix. -/
theorem Post.contents (h : Post s o t es) (cap : s.regs R.size ≤ 8388608) (os : OS s o f err)
    (pass : t.mem 50005 = 1) : err = none ∧ f.descriptor = f.entry ∧ f.contents.length = f.size ∧
    f.size ≤ s.regs R.size ∧ f.size ≤ f.limit ∧ f.closed ∧
    HostPacking.pack (s.regs R.width) (HostPath.cells t.mem (s.regs R.data) (count s o)) = some f.contents := by
  have eq := h.refines cap os
  rw [result, ite_eq_left pass, h.count_eq pass] at eq
  split at eq
  · rename_i success
    exact ⟨success.2, HostFile.read_exact eq.symm⟩
  · contradiction

end FormLang.Stage2.HostedFile.Read
