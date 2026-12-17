import FormLang.Stage2.HostedFileEgressPhysical
import FormLang.Stage2.HostedFileWriteActions

/-!
# Canonical slot-20 replies from physical snapshots

The cached x86 model admits arbitrary naturals in RAX and RAM. The file
service requires bounded words. `Fits` is exactly the representation
condition for the observations in `Packets` on a measured input. It
requires no successful call, agreement of the windows or truth of a stat.
-/
namespace FormLang.Stage2.HostedFile.Egress
open Artifact (Bytes)
open LinuxMetadata (Plan)
open ProofGate.Egress (Output Issued)

/-- `st_mode` is already decoded modulo 2^32, including on a dirty stat. -/
def StatFits (s : LinuxMetadata.Stat) : Prop :=
  s.reply.x.r 0 < 2^64 ∧ s.raw.id.1 < 2^64 ∧ s.raw.id.2 < 2^64 ∧ s.raw.size < 2^64

structure Fits (p : Plan) (bs : Bytes) : Prop where
  directory : p.directory.x.r 0 < 2^64
  prior : StatFits p.prior
  random : p.random.x.r 0 < 2^64
  create : p.create.x.r 0 < 2^64
  initial : StatFits p.first
  write : p.w.x.r 0 < 2^64
  chmod : p.chmod.x.r 0 < 2^64
  sync : p.sync.x.r 0 < 2^64
  after : StatFits p.after
  pread : p.r.x.r 0 < 2^64
  right : ∀ i ≤ bs.length/8, p.right.cell p.r.x i < 2^64
  close : p.c.x.r 0 < 2^64
  sibling : StatFits p.sibling
  target : StatFits p.target
  rename : p.rename.x.r 0 < 2^64

/-- Physical addresses are byte addresses. Project the low 64 bits for
all words, but only claim raw agreement where proved representable. -/
private def capture (phys : Nat → Nat) (r : LinuxFile.Reply) : Reply where
  rc := r.x.r 0 % 2^64
  words i := r.x.m.mem (phys (LinuxPort.addr i)) % 2^64
  rc_lt := Nat.mod_lt _ (by decide)
  bounded _ _ := Nat.mod_lt _ (by decide)

private def stat (s : LinuxMetadata.Stat) : Reply := capture s.phys s.reply

/-- No status or payload parameter. Use each stat's own map, the layout
of getrandom for the name, and the *right* window map for pread. The
ignored cleanup and release slots are populated from their own packets. -/
def canonical (j : Output) : WriteReplies :=
  let p := j.packets
  let raw := capture j.buf.layout.phys
  ⟨⟨raw p.directory, stat p.prior, raw p.random, raw p.create, stat p.first⟩,
   ⟨raw p.w, raw p.chmod, raw p.sync, stat p.after, capture p.right.phys p.r⟩,
   ⟨stat p.sibling, stat p.target, raw p.rename⟩,
   ⟨raw p.c, stat p.cleanup, raw p.unlink, raw p.release⟩⟩

variable {bs seed : Bytes} {p : Plan} {j : Output} {w : WriteReplies}

private theorem stat_packet {s : LinuxMetadata.Stat} (fits : StatFits s) : StatPacket (stat s) s := by
  obtain ⟨rc,dev,ino,size⟩ := fits
  refine ⟨Nat.mod_eq_of_lt rc,?_⟩
  change LinuxMetadata.Fields.mk (s.raw.id.1 % 2^64, s.raw.id.2 % 2^64)
    (s.cell s.reply.x 3 % 2^64 % 2^32) (s.raw.size % 2^64) = s.raw
  rw [Nat.mod_eq_of_lt dev, Nat.mod_eq_of_lt ino, Nat.mod_eq_of_lt size,
    Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 from Nat.pow_dvd_pow _ (by decide))]
  rfl

theorem Fits.packets (f : Fits j.packets bs) : Packets j.packets bs (canonical j) :=
  ⟨Nat.mod_eq_of_lt f.directory, stat_packet f.prior, Nat.mod_eq_of_lt f.random,
   Nat.mod_eq_of_lt f.create, stat_packet f.initial, Nat.mod_eq_of_lt f.write,
   Nat.mod_eq_of_lt f.chmod, Nat.mod_eq_of_lt f.sync, stat_packet f.after,
   Nat.mod_eq_of_lt f.pread, fun i le => Nat.mod_eq_of_lt (f.right i le),
   Nat.mod_eq_of_lt f.close, stat_packet f.sibling, stat_packet f.target, Nat.mod_eq_of_lt f.rename⟩

private theorem StatPacket.fits {r : Reply} {s : LinuxMetadata.Stat} (h : StatPacket r s) :
    StatFits s := by
  rw [StatFits, ← h.rc, ← h.fields]
  exact ⟨r.rc_lt,r.bounded 54000 (by decide),r.bounded 54001 (by decide),r.bounded 54006 (by decide)⟩

theorem Packets.fits (h : Packets p bs w) (room : bs.length/8 < 2000000) : Fits p bs := by
  refine ⟨h.directory ▸ w.opening.directory.rc_lt, h.prior.fits, h.random ▸ w.opening.random.rc_lt,
    h.create ▸ w.opening.create.rc_lt, h.initial.fits, h.write ▸ w.data.write.rc_lt,
    h.chmod ▸ w.data.chmod.rc_lt, h.sync ▸ w.data.sync.rc_lt, h.after.fits,
    h.pread ▸ w.data.pread.rc_lt, ?_, h.close ▸ w.clean.close.rc_lt, h.sibling.fits,
    h.target.fits, h.rename ▸ w.commit.rename.rc_lt⟩
  intro i le
  rw [← h.right i le]
  exact w.data.pread.bounded _ (by omega)

/-- No out-of-range value can be made to match by truncating it. -/
theorem fits_iff (j : Output) (room : bs.length/8 < 2000000) :
    Fits j.packets bs ↔ ∃ w, Packets j.packets bs w :=
  ⟨fun f => ⟨canonical j,f.packets⟩, fun ⟨_,h⟩ => h.fits room⟩

/-- The sixteen bytes actually used to construct the private name agree
independently of the count. A short return still fails its own guard. -/
theorem canonical_random (j : Output) :
    bytes (canonical j).opening.random.words 55000 16 = LinuxPath.random j.buf.layout j.packets.random.x := by
  have low (v : Nat) : Backend.Rv64.le (v % 2^64) 8 = Backend.Rv64.le v 8 := LinuxPack.le_low v 8
  have raw : octets (canonical j).opening.random.words 55000 2 =
      LinuxPath.random j.buf.layout j.packets.random.x := by
    simp only [octets, HostPath.cells, canonical, capture, LinuxPath.random, LinuxPack.ramWords,
      LinuxPack.wire, List.flatMap_map, low]
  change (octets (canonical j).opening.random.words 55000 2).take 16 = _
  rw [raw, List.take_of_length_le (by simp)]

theorem canonical_sibling (j : Output) (s : HostPath.Parts) :
    Write.stage s (canonical j).opening = ProofGate.Egress.sibling j.buf j.packets s := by
  rw [Write.stage, canonical_random]

theorem Fits.issued {m : Nat → Nat} {n : Nat} {r : HostFile.Request} {s : HostPath.Parts}
    {after : Bool × HostPath.Files} (f : Fits j.packets bs) (cand : HostFile.candidate m n = some bs)
    (ready : j.Ready seed m bs) (run : Issued j seed m bs r s after) :
    Write.Admit 3 bs (canonical j) ↔ after.1 = true :=
  f.packets.issued_ready cand ready run

end FormLang.Stage2.HostedFile.Egress
