import FormLang.Stage2.LinuxMetadataOpen

/-! The gap from a completed write to `pread64` (or `abort_stage`).
The mode, descriptor identity, size, fchmod and fsync results come from
independent replies. In particular a successful chmod is not evidence
that fstat will observe the requested mode. -/
namespace FormLang.Stage2.LinuxMetadata
open HostFile (Mode Write)
open NativeFileProtocol (Identity)

/-- The OS packet, before the glue's result store. The outer option
represents whether the observation is usable at all. -/
def Stat.entry (s : Stat) := lookup (s.reply.x.r 0) s.raw

/-- HostFile.Write has no descriptor stat error field. An unusable mode
on error cannot equal any of the literal permissions in the caller. -/
def Stat.permission (s : Stat) := if s.reply.x.r 0 = 0 then s.raw.mode else 0

/-- An unusable final target lookup must not be reported as *confirmed*
absence. Even with a zero in the unused rename packet, record rejection.
On a reached rename the target observation is always usable. -/
def Plan.renamed (p : Plan) := p.target.entry.isSome && p.rename.x.r 0 == 0

/-- A projection of OS fields, not an agreement on resulting control flow.
Slots for unreached sites can be completed by arbitrary error replies.
`size` is the usual stat coherence premise for a regular descriptor. There
is no premise comparing the descriptor with the *intended* bytes or size. -/
structure Observed {p : Plan} (a : Opened p) (o : Write) : Prop where
  prior : o.stage.prior = a.prior
  created : o.stage.created = a.created
  chmod : o.chmodOK = (p.chmod.x.r 0 == 0)
  sync : o.syncOK = (p.sync.x.r 0 == 0)
  mode : o.modeAfter = p.after.permission
  descriptor : regular (p.after.reply.x.r 0) p.after.raw → o.descriptorAfter = p.after.raw.id
  size : regular (p.after.reply.x.r 0) p.after.raw → o.stage.contents.length = p.after.raw.size
  sibling : o.stage.siblingAfter = p.sibling.entry.join
  target : o.stage.targetAfter = p.target.entry.join
  rename : o.renameOK = p.renamed

/-- Fill exactly those fields from packets. The transport observation,
private inode contents and attempted cleanup are independent of these. -/
def Opened.observe {p : Plan} (a : Opened p) (o : Write) : Write :=
  { o with
    stage := { o.stage with
      prior := a.prior
      created := a.created
      siblingAfter := p.sibling.entry.join
      targetAfter := p.target.entry.join }
    chmodOK := p.chmod.x.r 0 == 0
    syncOK := p.sync.x.r 0 == 0
    descriptorAfter := p.after.raw.id
    modeAfter := p.after.permission
    renameOK := p.renamed }

theorem Opened.observed {p : Plan} (a : Opened p) (o : Write)
    (size : regular (p.after.reply.x.r 0) p.after.raw → o.stage.contents.length = p.after.raw.size) :
    Observed a (a.observe o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, size, rfl, rfl, rfl⟩

/-- Literal `q` assignments at lines 327 through 332. -/
def permission (mode : Mode) : Nat :=
  if number mode = 3 then 33152 else if number mode = 4 then 33216 else 33188

theorem permission_exact (m : Mode) : permission m = m.expected ∧
    32768 ≤ m.expected ∧ m.expected < 36864 := by cases m <;> decide

/-- The stat branch must first check regularity. Merely having the right
low bits in an old stat buffer does not bypass an fstat error. -/
def readback (created : Identity) (mode : Mode) (size rc : Nat) (v : Fields) : Bool :=
  regular rc v && identical v.id created && v.size == size && v.mode == permission mode

/-- Actual return states determine if the later calls happen and which
snapshot the next command (close or pread64) starts from. -/
def Check {p : Plan} (a : Opened p) (x y : Cursor) (mode : Mode) (size : Nat) (ok : Bool) : Prop :=
  ∃ c, Ran x (.chmod a.fd mode) p.chmod c ∧
    if c.value = 0 then
      ∃ s, Ran c.next (.sync a.fd) p.sync s ∧
        if s.value = 0 then
          ∃ t, Ran s.next (.descriptor a.fd) p.after.reply t ∧ y = p.after.next t ∧
            ok = readback a.created mode size t.value (p.after.fields t)
        else y = s.next ∧ ok = false
    else y = c.next ∧ ok = false

theorem check_run {p : Plan} (a : Opened p) (x mode size) : ∃ y ok, Check a x y mode size ok := by
  obtain ⟨c, chmod, _⟩ := run x (.chmod a.fd mode) p.chmod
  by_cases perm : c.value = 0
  · obtain ⟨s, sync, _⟩ := run c.next (.sync a.fd) p.sync
    by_cases flushed : s.value = 0
    · obtain ⟨t, stat, _⟩ := run s.next (.descriptor a.fd) p.after.reply
      refine ⟨p.after.next t, readback a.created mode size t.value (p.after.fields t), c, chmod, ?_⟩
      rw [ite_eq_left perm]
      exact ⟨s, sync, by rw [ite_eq_left flushed]; exact ⟨t, stat, rfl, rfl⟩⟩
    · refine ⟨s.next, false, c, chmod, ?_⟩
      rw [ite_eq_left perm]
      exact ⟨s, sync, by rw [ite_eq_right flushed]; exact ⟨rfl, rfl⟩⟩
  · exact ⟨c.next, false, c, chmod, by rw [ite_eq_right perm]; exact ⟨rfl, rfl⟩⟩

variable {p : Plan} {a : Opened p} {o : Write} {x y : Cursor} {mode : Mode} {size : Nat} {ok : Bool}

theorem Check.raw (h : Check a x y mode size ok) :
    ok = ((p.chmod.x.r 0 == 0) && (p.sync.x.r 0 == 0) &&
      readback a.created mode size (p.after.reply.x.r 0) p.after.raw) := by
  obtain ⟨c, chmod, rest⟩ := h
  rw [← chmod.value]
  split at rest
  · rename_i perm
    obtain ⟨s, sync, tail⟩ := rest
    rw [← sync.value, perm]
    split at tail
    · rename_i flushed
      obtain ⟨t, stat, _, eq⟩ := tail
      rw [eq, stat.fields, stat.value, flushed]
      simp
    · rename_i bad
      simp [tail.2, bad]
  · rename_i bad
    simp [rest.2, bad]

private theorem permission_valid (s : Stat) (m : Mode) :
    s.permission = m.expected ↔ regular (s.reply.x.r 0) s.raw ∧ s.raw.mode = permission m := by
  obtain ⟨same, lo, hi⟩ := permission_exact m
  rw [Stat.permission, regular_iff, same]
  split <;> omega

/-- This is the metadata bit used by LinuxFile, *derived* from the trace,
including bad returns, changed identities, wrong sizes and wrong modes. -/
theorem Check.exact (h : Check a x y mode size ok) (os : Observed a o) :
    ok = LinuxFile.metadata o mode size := by
  rw [h.raw, LinuxFile.metadata, os.chmod, os.sync, os.mode, os.created]
  apply Bool.eq_iff_iff.mpr
  simp only [readback, Bool.and_eq_true, identical_iff, beq_iff_eq, permission_valid]
  constructor
  · rintro ⟨⟨c, s⟩, ⟨⟨⟨stat, id⟩, sz⟩, perms⟩⟩
    exact ⟨⟨⟨⟨c, s⟩, (os.descriptor stat).trans id⟩, (os.size stat).trans sz⟩, stat, perms⟩
  · rintro ⟨⟨⟨⟨c, s⟩, id⟩, sz⟩, stat, perms⟩
    exact ⟨⟨c, s⟩, ⟨⟨stat, (os.descriptor stat).symm.trans id⟩, (os.size stat).symm.trans sz⟩, perms⟩

end FormLang.Stage2.LinuxMetadata
