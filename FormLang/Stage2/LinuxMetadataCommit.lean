import FormLang.Stage2.LinuxMetadataCheck

/-! Sibling and destination rechecks, one rename, and best-effort cleanup
in `files.form`. A late stat error is distinct from ENOENT. A changed
regular sibling skips cleanup altogether. A stat fault in state 6 may
still reach a *fresh* state-8 observation, not an unconditional unlink.
No assumption is made that the parent close or unlink succeeds. -/
namespace FormLang.Stage2.LinuxMetadata
open HostFile (Mode Write)
open NativeFileProtocol (Identity)

/-- After the first stat recorded a staged identity, aborts may unlink
only after a separate no-follow stat of the sibling. -/
def Cleanup {p} (a : Opened p) (x : Cursor) : Prop :=
  ∃ s, Ran x (.sibling a.parent) p.cleanup.reply s ∧
    if regular s.value (p.cleanup.fields s) && identical (p.cleanup.fields s).id a.created then
      Remove p (p.cleanup.next s) a.parent
    else Release p (p.cleanup.next s) a.parent

theorem cleanup_run {p} (a : Opened p) (x) : Cleanup a x := by
  obtain ⟨s, steps, _⟩ := run x (.sibling a.parent) p.cleanup.reply
  refine ⟨s, steps, ?_⟩
  split
  · exact remove_run ..
  · exact release_run ..

/-- Both the successful and failed renames have exactly one command.
The status comes from the saved word, not the subsequent parent release. -/
def Rename {p} (a : Opened p) (x : Cursor) (mode : Mode) (success : Bool) : Prop :=
  ∃ r, Ran x (.rename a.parent mode) p.rename r ∧
    if r.value = 0 then Release p r.next a.parent ∧ success = true
    else Cleanup a r.next ∧ success = false

theorem rename_run {p} (a : Opened p) (x mode) : ∃ success, Rename a x mode success := by
  obtain ⟨r, steps, _⟩ := run x (.rename a.parent mode) p.rename
  by_cases good : r.value = 0
  · exact ⟨true, r, steps, by rw [ite_eq_left good]; exact ⟨release_run .., rfl⟩⟩
  · exact ⟨false, r, steps, by rw [ite_eq_right good]; exact ⟨cleanup_run .., rfl⟩⟩

/-- State 7: both paths rely on the caller's saved `prior` bit. A present
entry requires both component tests. Only ENOENT can re-confirm absence. -/
def unchanged (prior : Option Identity) (rc : Nat) (v : Fields) : Bool :=
  match lookup rc v, prior with
  | some none, none => true
  | some (some id), some old => identical id old
  | _, _ => false

theorem unchanged_iff (prior rc v) :
    unchanged prior rc v = true ↔ lookup rc v = some prior := by
  unfold unchanged
  cases lookup rc v with
  | none => cases prior <;> simp
  | some a => cases a <;> cases prior <;> simp [identical_iff]

def Recheck {p} (a : Opened p) (x : Cursor) (mode : Mode) (success : Bool) : Prop :=
  ∃ t, Ran x (.target a.parent) p.target.reply t ∧
    if unchanged a.prior t.value (p.target.fields t) then
      Rename a (p.target.next t) mode success
    else Cleanup a (p.target.next t) ∧ success = false

theorem recheck_run {p} (a : Opened p) (x mode) : ∃ success, Recheck a x mode success := by
  obtain ⟨t, stat, _⟩ := run x (.target a.parent) p.target.reply
  by_cases good : unchanged a.prior t.value (p.target.fields t) = true
  · obtain ⟨ok, moved⟩ := rename_run a (p.target.next t) mode
    exact ⟨ok, t, stat, by rw [ite_eq_left good]; exact moved⟩
  · exact ⟨false, t, stat, by rw [ite_eq_right good]; exact ⟨cleanup_run .., rfl⟩⟩

/-- State 6. The sibling must still be regular and have the identity saved
by the first descriptor stat. A replacement entry goes to close_parent. -/
def Commit {p} (a : Opened p) (x : Cursor) (mode : Mode) (success : Bool) : Prop :=
  ∃ s, Ran x (.sibling a.parent) p.sibling.reply s ∧
    if regular s.value (p.sibling.fields s) then
      if identical (p.sibling.fields s).id a.created then
        Recheck a (p.sibling.next s) mode success
      else Release p (p.sibling.next s) a.parent ∧ success = false
    else Cleanup a (p.sibling.next s) ∧ success = false

theorem commit_run {p} (a : Opened p) (x mode) : ∃ success, Commit a x mode success := by
  obtain ⟨s, stat, _⟩ := run x (.sibling a.parent) p.sibling.reply
  by_cases reg : regular s.value (p.sibling.fields s) = true
  · by_cases same : identical (p.sibling.fields s).id a.created = true
    · obtain ⟨ok, next⟩ := recheck_run a (p.sibling.next s) mode
      exact ⟨ok, s, stat, by rw [ite_eq_left reg, ite_eq_left same]; exact next⟩
    · refine ⟨false, s, stat, ?_⟩
      rw [ite_eq_left reg, ite_eq_right same]
      exact ⟨release_run .., rfl⟩
  · exact ⟨false, s, stat, by rw [ite_eq_right reg]; exact ⟨cleanup_run .., rfl⟩⟩

variable {p : Plan} {a : Opened p} {x : Cursor} {mode : Mode} {success : Bool} {o : Write}

theorem lookup_present (rc v id) : lookup rc v = some (some id) ↔
    regular rc v = true ∧ identical v.id id = true := by
  rw [lookup, identical_iff]
  split
  · rename_i good
    simp [good]
  · rename_i bad
    split <;> simp [bad]

/-- Which cleanup branch actually ran. The result of the later unlink
is not a premise and has no bearing on the reported failure. -/
theorem Cleanup.branch (h : Cleanup a x) :
    ∃ s, Ran x (.sibling a.parent) p.cleanup.reply s ∧
      if p.cleanup.entry = some (some a.created) then Remove p (p.cleanup.next s) a.parent
      else Release p (p.cleanup.next s) a.parent := by
  obtain ⟨s, trace, branch⟩ := h
  refine ⟨s, trace, ?_⟩
  simp only [trace.value, trace.fields, Bool.and_eq_true] at branch
  simp only [Stat.entry, lookup_present]
  exact branch

theorem Rename.exact (h : Rename a x mode success) : success = true ↔ p.rename.x.r 0 = 0 := by
  obtain ⟨r, moved, rest⟩ := h
  rw [← moved.value]
  split at rest <;> simp_all only [Bool.false_eq_true, iff_self]

theorem Recheck.exact (h : Recheck a x mode success) :
    success = true ↔ p.target.entry = some a.prior ∧ p.rename.x.r 0 = 0 := by
  obtain ⟨t, stat, rest⟩ := h
  rw [Stat.entry, ← stat.fields, ← stat.value, ← unchanged_iff]
  split at rest
  · rename_i same
    rw [and_iff_right same, rest.exact]
  · rename_i bad
    simp [bad, rest.2]

/-- Raw success criterion independent of `HostFile.Write`, even for late
errors and for an arbitrarily dirty return packet at an unreached rename. -/
theorem Commit.raw (h : Commit a x mode success) :
    success = true ↔ p.sibling.entry = some (some a.created) ∧
      p.target.entry = some a.prior ∧ p.rename.x.r 0 = 0 := by
  obtain ⟨s, stat, rest⟩ := h
  rw [Stat.entry, ← stat.fields, ← stat.value, lookup_present]
  split at rest
  · rename_i reg
    split at rest
    · rename_i same
      rw [and_iff_right (And.intro reg same), rest.exact]
    · rename_i bad
      simp [bad, rest.2]
  · rename_i bad
    simp [bad, rest.2]

theorem Commit.exact (h : Commit a x mode success) (os : Observed a o) :
    success = true ↔ LinuxFile.entries o ∧ o.renameOK := by
  rw [h.raw, LinuxFile.entries, os.sibling, os.target, os.prior, os.created, os.rename, Plan.renamed]
  cases p.sibling.entry <;> cases p.target.entry <;> simp [and_assoc]

/-- Positive evidence of the three reached SYSCALL fragments and the
ignored release, all using the same parent. The rename command here is
316 with flag 1 in exclusive mode, and 264 otherwise (`call`). -/
theorem Commit.issued (h : Commit a x mode true) :
    ∃ s t r, Ran x (.sibling a.parent) p.sibling.reply s ∧
      Ran (p.sibling.next s) (.target a.parent) p.target.reply t ∧
      Ran (p.target.next t) (.rename a.parent mode) p.rename r ∧
      r.value = 0 ∧ Release p r.next a.parent := by
  obtain ⟨s, stage, tail⟩ := h
  split at tail
  case isFalse => exact absurd tail.2 (by decide)
  split at tail
  case isFalse => exact absurd tail.2 (by decide)
  obtain ⟨t, target, tail⟩ := tail
  split at tail
  case isFalse => exact absurd tail.2 (by decide)
  obtain ⟨r, rename, tail⟩ := tail
  split at tail
  · exact ⟨s, t, r, stage, target, rename, by assumption, tail.1⟩
  · exact absurd tail.2 (by decide)

end FormLang.Stage2.LinuxMetadata
