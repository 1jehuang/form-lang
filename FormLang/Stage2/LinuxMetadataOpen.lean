import FormLang.Stage2.LinuxMetadataCalls

/-! Command 4 from `directory` through `stage_fd`. A `Plan` supplies
independent post-kernel states, not the control flow. Only reached sites
have traces. In particular successful exclusive creation, regularity,
ENOENT, the two saved descriptors and an exact getrandom return are not
assumptions. The pathname bytes (including the computed random sibling)
and private candidate are still caller contracts at the relevant cuts. -/
namespace FormLang.Stage2.LinuxMetadata
open LinuxFile (Reply Window StagePorts)
open HostFile (Mode)
open NativeFileProtocol (Identity)

/-- Snapshots at different sites may have entirely different physical
frames. Repeated calls (initial, recheck and cleanup) have distinct replies. -/
structure Plan where
  directory : Reply
  prior : Stat
  random : Reply
  packName : Gap random
  create : Reply
  first : Stat
  packed : Window first.reply.frame 10000000
  w : Reply
  chmod : Reply
  sync : Reply
  after : Stat
  r : Reply
  c : Reply
  left : Window r.frame 10000000
  right : Window r.frame 12000000
  sibling : Stat
  target : Stat
  rename : Reply
  cleanup : Stat
  unlink : Reply
  release : Reply

structure Handles where
  parent : Nat
  prior : Option Identity
  fd : Nat
  created : Identity

structure Opened (p : Plan) extends Handles where
  initial : Returned p.first.reply

def Opened.start {p} (a : Opened p) : Cursor := p.first.unpack.next a.initial

/-- `y` will be the state reached by the command(s) between write and
pread. The special case of a failing write has no such command. -/
def Opened.ports {p} (a : Opened p) (y : Cursor) : StagePorts :=
  ⟨a.fd, _, a.start.x, a.start.hit, y.frame, y.x, y.hit, p.w, p.r, p.c, p.packed, p.left, p.right⟩

/-- `close_parent` ignores even a negative return. -/
def Release (p : Plan) (x : Cursor) (parent : Nat) : Prop :=
  ∃ z, Ran x (.release parent) p.release z

theorem release_run (p x parent) : Release p x parent := by
  obtain ⟨z, steps, _⟩ := run x (.release parent) p.release
  exact ⟨z, steps⟩

/-- `unlink` is best effort. No success or absence of residue follows. -/
def Remove (p : Plan) (x : Cursor) (parent : Nat) : Prop :=
  ∃ z, Ran x (.unlink parent) p.unlink z ∧ Release p z.next parent

theorem remove_run (p x parent) : Remove p x parent := by
  obtain ⟨z, steps, _⟩ := run x (.unlink parent) p.unlink
  exact ⟨z, steps, release_run ..⟩

/-- Absence is allowed in all three write modes. Existing *regular* files
are allowed only on the replacing paths. -/
def available (mode : Mode) (rc : Nat) (v : Fields) : Option (Option Identity) :=
  match lookup rc v with
  | some (some id) => if number mode = 5 then none else some (some id)
  | other => other

theorem available_iff (mode rc v prior) : available mode rc v = some prior ↔
    lookup rc v = some prior ∧ (mode = .exclusive → prior = none) := by
  unfold available
  cases lookup rc v with
  | none => simp
  | some a => cases a <;> cases mode <;> cases prior <;> simp [number]

/-- No unlink if the exclusive open fails. A stat failure after the open
but before saving an identity reaches the `created = 0` cleanup arm. -/
def Create (p : Plan) (x : Cursor) (parent : Nat) (prior : Option Identity)
    (out : Option (Opened p)) : Prop :=
  ∃ f, Ran x (.create parent) p.create f ∧
    if f.value > 2147483647 then Release p f.next parent ∧ out = none
    else ∃ z, Ran f.next (.descriptor f.value) p.first.reply z ∧
      if regular z.value (p.first.fields z) then
        out = some ⟨⟨parent, prior, f.value, (p.first.fields z).id⟩, z⟩
      else (∃ c, Transfer (p.first.next z) .close f.value 0 p.c c ∧ Remove p c.next parent) ∧
        out = none

def PrepareName (p : Plan) (x : Cursor) (parent : Nat) (prior : Option Identity)
    (out : Option (Opened p)) : Prop :=
  ∃ r, Ran x .random p.random r ∧
    if r.value = 16 then Create p (p.packName.next r) parent prior out
    else Release p r.next parent ∧ out = none

def Opening (x : Cursor) (p : Plan) (mode : Mode) (out : Option (Opened p)) : Prop :=
  ∃ d, Ran x .directory p.directory d ∧
    if d.value > 2147483647 then out = none
    else ∃ t, Ran d.next (.target d.value) p.prior.reply t ∧
      match available mode t.value (p.prior.fields t) with
      | none => Release p (p.prior.next t) d.value ∧ out = none
      | some prior => PrepareName p (p.prior.next t) d.value prior out

private theorem create_run (p x parent prior) : ∃ out, Create p x parent prior out := by
  obtain ⟨f, steps, _⟩ := run x (.create parent) p.create
  by_cases bad : f.value > 2147483647
  · exact ⟨none, f, steps, by rw [ite_eq_left bad]; exact ⟨release_run .., rfl⟩⟩
  obtain ⟨z, stat, _⟩ := run f.next (.descriptor f.value) p.first.reply
  by_cases good : regular z.value (p.first.fields z) = true
  · refine ⟨some ⟨⟨parent, prior, f.value, (p.first.fields z).id⟩, z⟩, f, steps, ?_⟩
    rw [ite_eq_right bad]
    exact ⟨z, stat, by rw [ite_eq_left good]⟩
  obtain ⟨c, closed⟩ := transfer (p.first.next z) .close f.value 0 p.c
  refine ⟨none, f, steps, ?_⟩
  rw [ite_eq_right bad]
  refine ⟨z, stat, ?_⟩
  rw [ite_eq_right good]
  exact ⟨⟨c, closed, remove_run ..⟩, rfl⟩

private theorem name_run (p x parent prior) : ∃ out, PrepareName p x parent prior out := by
  obtain ⟨r, steps, _⟩ := run x .random p.random
  by_cases full : r.value = 16
  · obtain ⟨out, trace⟩ := create_run p (p.packName.next r) parent prior
    exact ⟨out, r, steps, by rw [ite_eq_left full]; exact trace⟩
  · exact ⟨none, r, steps, by rw [ite_eq_right full]; exact ⟨release_run .., rfl⟩⟩

theorem opening_run (x p mode) : ∃ out, Opening x p mode out := by
  obtain ⟨d, dir, _⟩ := run x .directory p.directory
  by_cases bad : d.value > 2147483647
  · exact ⟨none, d, dir, by rw [ite_eq_left bad]⟩
  obtain ⟨t, stat, _⟩ := run d.next (.target d.value) p.prior.reply
  cases old : available mode t.value (p.prior.fields t) with
  | none =>
    refine ⟨none, d, dir, ?_⟩
    rw [ite_eq_right bad]
    exact ⟨t, stat, by rw [old]; exact ⟨release_run .., rfl⟩⟩
  | some prior =>
    obtain ⟨out, trace⟩ := name_run p (p.prior.next t) d.value prior
    refine ⟨out, d, dir, ?_⟩
    rw [ite_eq_right bad]
    exact ⟨t, stat, by rw [old]; exact trace⟩

/-- Independent projection of the raw OS packets. No post-command states
or Form registers occur in this specification. -/
def Plan.handles (p : Plan) (mode : Mode) : Option Handles :=
  if p.directory.x.r 0 > 2147483647 then none else
  (available mode (p.prior.reply.x.r 0) p.prior.raw).bind fun prior =>
    if p.random.x.r 0 = 16 then
      if p.create.x.r 0 > 2147483647 then none
      else if regular (p.first.reply.x.r 0) p.first.raw then
        some ⟨p.directory.x.r 0, prior, p.create.x.r 0, p.first.raw.id⟩
      else none
    else none

private theorem Create.exact {p x parent prior out} (h : Create p x parent prior out) :
    out.map Opened.toHandles =
      if p.create.x.r 0 > 2147483647 then none
      else if regular (p.first.reply.x.r 0) p.first.raw then
        some ⟨parent, prior, p.create.x.r 0, p.first.raw.id⟩
      else none := by
  obtain ⟨f, opened, rest⟩ := h
  rw [← opened.value]
  split
  · rename_i bad
    rw [ite_eq_left bad] at rest
    rw [rest.2]; rfl
  · rename_i good
    rw [ite_eq_right good] at rest
    obtain ⟨z, stat, tail⟩ := rest
    rw [stat.fields, stat.value] at tail
    split at tail
    · rename_i valid
      rw [tail, ite_eq_left valid]; rfl
    · rename_i bad
      rw [tail.2, ite_eq_right bad]; rfl

theorem Opening.exact {x p mode out} (h : Opening x p mode out) :
    out.map Opened.toHandles = p.handles mode := by
  obtain ⟨d, dir, rest⟩ := h
  rw [Plan.handles, ← dir.value]
  split
  · rename_i bad
    rw [ite_eq_left bad] at rest
    rw [rest]; rfl
  · rename_i good
    rw [ite_eq_right good] at rest
    obtain ⟨t, stat, tail⟩ := rest
    rw [stat.fields, stat.value] at tail
    split at tail
    · rename_i absent
      rw [tail.2, absent]; rfl
    · rename_i prior old
      obtain ⟨r, random, next⟩ := tail
      rw [old, Option.bind_some, ← random.value]
      split at next
      · rename_i full
        rw [ite_eq_left full]
        exact next.exact
      · rename_i short
        rw [next.2, ite_eq_right short]; rfl

/-- Exact reached-site facts, in particular a collision in exclusive mode
cannot reach the write site. Neither descriptor is supplied by the caller. -/
theorem Opening.saved {x p mode a} (h : Opening x p mode (some a)) :
    a.parent = p.directory.x.r 0 ∧ a.parent ≤ 2147483647 ∧
    lookup (p.prior.reply.x.r 0) p.prior.raw = some a.prior ∧
    (mode = .exclusive → a.prior = none) ∧ p.random.x.r 0 = 16 ∧
    a.fd = p.create.x.r 0 ∧ a.fd ≤ 2147483647 ∧ a.created = p.first.raw.id ∧
    regular (p.first.reply.x.r 0) p.first.raw := by
  have eq : p.handles mode = some a.toHandles := h.exact.symm
  unfold Plan.handles at eq
  split at eq <;> try contradiction
  rename_i dir
  obtain ⟨prior, old, eq⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨observed, exclusive⟩ := (available_iff ..).mp old
  split at eq <;> try contradiction
  rename_i full
  split at eq <;> try contradiction
  rename_i fd
  split at eq <;> try contradiction
  rename_i stat
  cases a with
  | mk handles z =>
    cases Option.some.inj eq
    exact ⟨rfl, Nat.le_of_not_gt dir, observed, exclusive, full, rfl, Nat.le_of_not_gt fd, rfl, stat⟩

end FormLang.Stage2.LinuxMetadata
