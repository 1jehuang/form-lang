import FormLang.Stage2.LinuxMetadataRun
import FormLang.Stage2.LinuxMetadataInput

/-! Packet-only controls. These statements require neither a supplied
HostFile report nor a premise about the truth of its fields. They classify
the caller's decision, not the truth of a Linux reply. The independent
file and directory contracts of `publish_exact` and `InputTrace.exact`
are still needed to say what bytes a successful call delivered. -/
namespace FormLang.Stage2.LinuxMetadata
open HostFile (Mode)
open LinuxFile (passes preadResult WithClose)

/-- A raw snapshot of the two private buffers *before* RET. Word `last`
is included even for an empty or word-aligned transfer. -/
def Plan.compared (p : Plan) (size last : Nat) : Prop :=
  p.r.x.r 0 = size ∧ p.left.words p.r.x last = p.right.words p.r.x last ∧ p.c.x.r 0 = 0

def Plan.attributes (p : Plan) (h : Handles) (mode : Mode) (size : Nat) : Prop :=
  p.chmod.x.r 0 = 0 ∧ p.sync.x.r 0 = 0 ∧ p.after.reply.x.r 0 = 0 ∧
  p.after.raw.id = h.created ∧ p.after.raw.size = size ∧ p.after.raw.mode = mode.expected

def Plan.transport (p : Plan) (h : Handles) (mode : Mode) (size last : Nat) : Prop :=
  p.w.x.r 0 = size ∧ p.attributes h mode size ∧ p.compared size last ∧
  p.sibling.entry = some (some h.created) ∧ p.target.entry = some h.prior ∧ p.rename.x.r 0 = 0

variable {p : Plan} {a : Opened p} {x y : Cursor} {mode : Mode} {size last : Nat}
  {success checked : Bool} {reached : Option (Opened p × Cursor)}

private theorem compared_iff {u v} (room : last < 2000000)
    (pair : WithClose y.frame y.x .pread a.fd size p.r p.c u v) :
    preadResult p.c.frame a.fd size last u v p.left p.right = true ↔ p.compared size last := by
  obtain ⟨rd, cl⟩ := pair.outcomes y.hit
  have same : LinuxFile.scan p.left p.right u last = true ↔
      p.left.words p.r.x last = p.right.words p.r.x last := by
    rw [← p.left.words_return room rd, ← p.right.words_return room rd]
    simp only [LinuxFile.scan, List.all_eq_true, beq_iff_eq, LinuxFile.Window.words,
      List.map_inj_left]
  simp only [preadResult, Bool.and_eq_true, same, rd.passes_iff, cl.passes_iff,
    LinuxFile.expected, LinuxFile.Value.eval, and_assoc, Plan.compared]

private theorem Finish.raw (room : last < 2000000) (h : Finish a y mode size last success) :
    success = true ↔ p.compared size last ∧ p.sibling.entry = some (some a.created) ∧
      p.target.entry = some a.prior ∧ p.rename.x.r 0 = 0 := by
  obtain ⟨v, z, pair, rest⟩ := h
  rw [← compared_iff (a := a) (y := y) room pair]
  split at rest
  · rename_i good
    rw [and_iff_right good, rest.raw]
  · rename_i bad
    simp [bad, rest.2]

private theorem Check.attributes (h : Check a x y mode size checked) :
    checked = true ↔ p.attributes a.toHandles mode size := by
  obtain ⟨same, lo, hi⟩ := permission_exact mode
  simp only [h.raw, readback, Bool.and_eq_true, regular_iff, identical_iff, beq_iff_eq,
    same, Plan.attributes, and_assoc]
  constructor
  · rintro ⟨c, s, st, _, _, rest⟩
    exact ⟨c, s, st, rest⟩
  · rintro ⟨c, s, st, id, sz, eq⟩
    exact ⟨c, s, st, eq.symm ▸ lo, eq.symm ▸ hi, id, sz, eq⟩

theorem StageTrace.raw (room : last < 2000000) (h : StageTrace a y mode size last success) :
    success = true ↔ p.transport a.toHandles mode size last := by
  obtain ⟨w, wr, rest⟩ := h
  have count : passes p.w.frame w.x .write a.fd size = true ↔ p.w.x.r 0 = size :=
    (LinuxFile.Ran.outcome wr a.start.hit p.w.hit).passes_iff .write a.fd size
  rw [Plan.transport, ← count]
  split at rest
  · rename_i full
    obtain ⟨ok, check, tail⟩ := rest
    rw [and_iff_right full, ← check.attributes]
    split at tail
    · rename_i valid
      rw [and_iff_right valid, Finish.raw room tail]
    · rename_i bad
      obtain ⟨_, _, _, failed⟩ := tail
      simp [bad, failed]
  · rename_i bad
    obtain ⟨_, _, _, _, failed⟩ := rest
    simp [bad, failed]

/-- Exact accept/reject on *every* returning packet family. Nothing about
the success bit is required of the kernel. The only numeric premise is
physical frame separation up to the last compared word. -/
theorem Trace.raw (room : last < 2000000) (h : Trace x p mode size last reached success) :
    success = true ↔ ∃ d, p.handles mode = some d ∧ p.transport d mode size last := by
  rw [← h.1.exact]
  cases reached with
  | none => simp [show success = false from h.2]
  | some pair =>
    obtain ⟨a, y⟩ := pair
    have body : StageTrace a y mode size last success := h.2
    simp [StageTrace.raw room body]

/-- Reading does not compare two scratch windows. Its *status* is exactly
the selected path/descriptor preflight, count and close packet. -/
theorem InputTrace.raw {input q missing next out} (h : InputTrace x input q missing next out) :
    out.isSome = true ↔ ∃ r, input.selected q = some r ∧ input.r.x.r 0 = r.size ∧ input.c.x.r 0 = 0 := by
  rw [← h.1.exact.2]
  cases next with
  | none => simp [show out = none from h.2]
  | some pair =>
    obtain ⟨r, u⟩ := pair
    obtain ⟨z, steps, eq⟩ := h.2
    obtain ⟨rd, cl⟩ := steps.outcomes r.start.hit
    simp only [eq, LinuxFile.inputResult, Bool.and_eq_true, rd.passes_iff, cl.passes_iff,
      LinuxFile.expected, LinuxFile.Value.eval, Option.map_some, Option.some.injEq, exists_eq_left']
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by decide) (by assumption)

/-- Independent faults are sufficient to reject. In particular a failed
target lookup with an absent prior cannot slip through as ENOENT, and a
failed close or rename cannot be rescued by a successful parent release. -/
theorem Trace.reject (room : last < 2000000) (h : Trace x p mode size last reached success)
    (fault : p.w.x.r 0 ≠ size ∨ p.chmod.x.r 0 ≠ 0 ∨ p.sync.x.r 0 ≠ 0 ∨
      p.after.reply.x.r 0 ≠ 0 ∨ p.after.raw.size ≠ size ∨ p.after.raw.mode ≠ mode.expected ∨
      p.r.x.r 0 ≠ size ∨ p.left.words p.r.x last ≠ p.right.words p.r.x last ∨
      p.c.x.r 0 ≠ 0 ∨ p.target.entry = none ∨ p.rename.x.r 0 ≠ 0) : success = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨d, _, w, ⟨perm, sync, stat, _, sz, md⟩, ⟨rd, same, closed⟩, _, target, rename⟩ :=
    (Trace.raw room h).mp ok
  simp [w, perm, sync, stat, sz, md, rd, same, closed, target, rename] at fault

/-- Successful terminal paths necessarily reached the actual entry recheck. -/
theorem StageTrace.commit (h : StageTrace a y mode size last true) :
    ∃ z : Returned p.c, Commit a z.next mode true := by
  obtain ⟨w, _, rest⟩ := h
  split at rest
  case isFalse => obtain ⟨_, _, _, _, bad⟩ := rest; contradiction
  obtain ⟨_, _, tail⟩ := rest
  split at tail
  case isFalse => obtain ⟨_, _, _, bad⟩ := tail; contradiction
  obtain ⟨_, z, _, final⟩ := tail
  split at final
  · exact ⟨z, final⟩
  · exact absurd final.2 (by decide)

/-- For an exclusive success, both target stats actually returned ENOENT
and the one rename used RENAME_NOREPLACE. State the actual LinuxPort event
including the pinned parent from the directory reply, the pair of concrete
byte pointers, and the arbitrary dirty sixth argument. -/
theorem Trace.exclusive (h : Trace x p .exclusive size last reached true) :
    let parent := p.directory.x.r 0
    p.prior.reply.x.r 0 = 18446744073709551614 ∧ p.target.reply.x.r 0 = 18446744073709551614 ∧
    ∃ (u : Cursor) (r : Returned p.rename),
      LinuxPort.Steps 0x180 (prepare u.frame u.x (.rename parent .exclusive)) 0x2ef r.x
        [(⟨316, parent, LinuxPort.addr 53000, parent, LinuxPort.addr 52000, 1,
            LinuxPort.word u.frame u.x 9986⟩, p.rename.x)] 16 ∧
      r.value = 0 ∧ Release p r.next parent := by
  cases reached with
  | none => exact absurd (show true = false from h.2) (by decide)
  | some pair =>
    obtain ⟨a, y⟩ := pair
    have first : Opening x p .exclusive (some a) := h.1
    have body : StageTrace a y .exclusive size last true := h.2
    obtain ⟨parent, _, old, prior, _⟩ := first.saved
    obtain ⟨z, commit⟩ := body.commit
    have target := (commit.raw.mp rfl).2.1
    rw [prior rfl] at old target
    obtain ⟨_, t, r, _, _, moved, zero, release⟩ := commit.issued
    dsimp only
    rw [← parent]
    exact ⟨(lookup_absent ..).mp old, (lookup_absent ..).mp target,
      p.target.next t, r, moved.1, zero, release⟩

end FormLang.Stage2.LinuxMetadata
