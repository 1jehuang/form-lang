import FormLang.Stage2.HostedFileWriteSpec
import FormLang.Stage2.ProofPathResult

/-!
# Slot 20 and the physical ELF publication packets

Match the values read by the two callers, not their verdicts. In particular
an arbitrary `pread64` snapshot is allowed, and a full return count alone
is never evidence of equal bytes. No cleanup or parent-release result is
part of the admission test. Filesystem effects below use the separate
pinned-directory and atomic-rename contracts of `ProofGate.Egress.Issued`.
-/
namespace FormLang.Stage2.HostedFile.Egress
open Artifact (Bytes)
open LinuxMetadata (Plan Handles)
open ProofGate.Egress (Output Issued)

/-- Each stat has its own physical map, including for failed calls. -/
structure StatPacket (r : Reply) (s : LinuxMetadata.Stat) : Prop where
  rc : r.rc = s.reply.x.r 0
  fields : r.fields = s.raw

/-- Raw observations affecting `Write.Admit`. The output of getrandom
selects the sibling name, but only its count is a branch guard. The right
window is the post-kernel state, not a reconstruction from the file. -/
structure Packets (p : Plan) (bs : Bytes) (w : WriteReplies) : Prop where
  directory : w.opening.directory.rc = p.directory.x.r 0
  prior : StatPacket w.opening.prior p.prior
  random : w.opening.random.rc = p.random.x.r 0
  create : w.opening.create.rc = p.create.x.r 0
  initial : StatPacket w.opening.initial p.first
  write : w.data.write.rc = p.w.x.r 0
  chmod : w.data.chmod.rc = p.chmod.x.r 0
  sync : w.data.sync.rc = p.sync.x.r 0
  after : StatPacket w.data.after p.after
  pread : w.data.pread.rc = p.r.x.r 0
  right : ∀ i ≤ bs.length/8, w.data.pread.words (12000000+i) = p.right.cell p.r.x i
  close : w.clean.close.rc = p.c.x.r 0
  sibling : StatPacket w.commit.sibling p.sibling
  target : StatPacket w.commit.target p.target
  rename : w.commit.rename.rc = p.rename.x.r 0

/-- Include word `length/8`, even for aligned and empty inputs. -/
def Source (p : Plan) (bs : Bytes) : Prop :=
  ∀ i ≤ bs.length/8, p.left.cell p.r.x i = HostPacking.paddedWord bs i

/-- Unreached `pread64` packets need not retain the packed candidate. -/
def SourceAtRead (p : Plan) (bs : Bytes) : Prop :=
  ∀ d, p.handles .regular = some d → p.w.x.r 0 = bs.length →
    p.attributes d .regular bs.length → Source p bs

/-- Both descriptors and identities are computed, including the prior
absence bit. There is no existential choice of handles by the OS. -/
def saved (o : OpenReplies) : Handles :=
  ⟨o.directory.rc, Write.previous o, o.create.rc, o.initial.fields.id⟩

variable {p : Plan} {bs : Bytes} {w : WriteReplies}

private theorem prior_iff (o : OpenReplies) (old) :
    LinuxMetadata.available .regular o.prior.rc o.prior.fields = some old ↔
      Open.proceed 3 o.prior = true ∧ Write.previous o = old := by
  rw [LinuxMetadata.available_iff, and_iff_left (by intro eq; contradiction)]
  cases reg : LinuxMetadata.regular o.prior.rc o.prior.fields <;>
    simp [LinuxMetadata.lookup, Open.proceed, Write.previous, Reply.regular, reg, Stat.enoent]

theorem Packets.handles_iff (h : Packets p bs w) (d : Handles) :
    p.handles .regular = some d ↔ Write.started 3 w.opening = true ∧ saved w.opening = d := by
  simp only [Plan.handles, ← h.directory, ← h.prior.rc, ← h.prior.fields, ← h.random,
    ← h.create, ← h.initial.rc, ← h.initial.fields, Option.ite_none_left_eq_some,
    Option.bind_eq_some_iff, prior_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    gt_iff_lt, Nat.not_lt, Write.started_iff, Reply.regular, saved, and_assoc,
    exists_and_left, exists_eq_left']

/-- A successful fstat is mandatory. Conversely the required mode already
implies the regular-file range, so the two metadata checks coincide. -/
theorem Packets.wrote_iff (h : Packets p bs w) :
    p.w.x.r 0 = bs.length ∧ p.attributes (saved w.opening) .regular bs.length ↔
      Write.wrote bs w.data = true ∧ Write.checked 3 bs w = true := by
  simp only [Plan.attributes, saved, Write.wrote, Write.checked, decide_eq_true_eq,
    Reply.regular, LinuxMetadata.regular_iff, h.write, h.chmod, h.sync, h.after.rc,
    h.after.fields, show writeMode 3 = .regular from rfl, and_assoc]
  constructor
  · rintro ⟨wr,perm,flush,stat,id,len,mode⟩
    obtain ⟨_,lo,hi⟩ := LinuxMetadata.permission_exact .regular
    exact ⟨wr,perm,flush,stat,mode.symm ▸ lo,mode.symm ▸ hi,id,len,mode⟩
  · rintro ⟨wr,perm,flush,stat,_,_,rest⟩
    exact ⟨wr,perm,flush,stat,rest⟩

theorem Packets.compared_iff (h : Packets p bs w) (src : Source p bs) :
    p.left.words p.r.x (bs.length/8) = p.right.words p.r.x (bs.length/8) ↔
      Write.compared bs w.data = true := by
  simp only [LinuxFile.Window.words, List.map_inj_left, List.mem_range, Nat.lt_succ_iff,
    Write.compared_iff]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [src i hi, h.right i hi]

theorem Packets.transport_iff (h : Packets p bs w)
    (src : p.w.x.r 0 = bs.length → p.attributes (saved w.opening) .regular bs.length → Source p bs) :
    p.transport (saved w.opening) .regular bs.length (bs.length/8) ↔
      Write.staged 3 bs w = true ∧ Commit.ok (Write.handles 3 bs w.opening) w.commit w.clean = true := by
  rw [Plan.transport, ← and_assoc, Write.staged]
  simp only [Bool.and_eq_true, beq_iff_eq, ← h.wrote_iff]
  symm
  rw [and_assoc, and_assoc]
  refine and_congr_right fun checked => ?_
  simp only [Plan.compared, h.compared_iff (src checked.1 checked.2), h.pread, Commit.ok_iff,
    Write.handles, h.close, Reply.regular, h.sibling.rc, h.sibling.fields, h.target.rc,
    h.target.fields, h.rename, saved, LinuxMetadata.Stat.entry, LinuxMetadata.lookup_present,
    LinuxMetadata.identical_iff, and_assoc]

/-- Only a reached comparison needs a source frame. This includes failures
of the comparison, close, either recheck and the rename itself. -/
theorem Packets.admit_iff_atRead (h : Packets p bs w) (src : SourceAtRead p bs) :
    Write.Admit 3 bs w ↔
      ∃ d, p.handles .regular = some d ∧ p.transport d .regular bs.length (bs.length/8) := by
  constructor
  · rintro ⟨started,rest⟩
    have opened := (h.handles_iff (saved w.opening)).mpr ⟨started,rfl⟩
    exact ⟨_,opened,(h.transport_iff (src _ opened)).mpr rest⟩
  · rintro ⟨d,opened,ran⟩
    obtain ⟨started,rfl⟩ := (h.handles_iff d).mp opened
    exact ⟨started,(h.transport_iff (src _ opened)).mp ran⟩

theorem Packets.admit_iff (h : Packets p bs w) (src : Source p bs) :
    Write.Admit 3 bs w ↔
      ∃ d, p.handles .regular = some d ∧ p.transport d .regular bs.length (bs.length/8) :=
  h.admit_iff_atRead fun _ _ _ _ => src

variable {j : Output} {seed : Bytes} {m : Nat → Nat} {r : HostFile.Request} {s : HostPath.Parts}
  {after : Bool × HostPath.Files}

theorem Packets.issued (h : Packets j.packets bs w) (src : Source j.packets bs)
    (run : Issued j seed m bs r s after) : Write.Admit 3 bs w ↔ after.1 = true :=
  (h.admit_iff src).trans run.raw.symm

/-- Refusal preserves the public destination, not necessarily the sibling:
the cleanup unlink, if reached, may itself have failed. -/
theorem Packets.refused (h : Packets j.packets bs w) (src : Source j.packets bs)
    (run : Issued j seed m bs r s after) (no : ¬ Write.Admit 3 bs w) :
    let id := j.store.pin s.parent
    after.1 = false ∧ after.2 id s.name = j.store.files id s.name := by
  have failed : after.1 ≠ true := fun yes => no ((h.issued src run).mpr yes)
  exact ⟨Bool.eq_false_iff.mpr failed,run.entry.trans (ite_eq_right failed)⟩

theorem Packets.committed (h : Packets j.packets bs w) (src : Source j.packets bs)
    (run : Issued j seed m bs r s after) (yes : Write.Admit 3 bs w) :
    let id := j.store.pin s.parent
    after.2 id s.name = some bs ∧ j.obs.stage.contents = bs ∧
    after.2 id (ProofGate.Egress.sibling j.buf j.packets s) = none ∧
    ProofGate.Egress.Committed j.buf (j.plan seed m s) s ∧ ProofGate.Renamed (j.plan seed m s) ∧
    ∀ u, r.ref = .supplied u → u.contents = bs :=
  run.committed ((h.issued src run).mp yes)

end FormLang.Stage2.HostedFile.Egress
