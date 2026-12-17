import FormLang.Stage2.HostedFileIngressRequest

/-!
# The five input replies from the mounted packet

The initial stat is always reached. Open needs a regular in-range entry,
descriptor stat and close need a returned fd, and the probe needs a match.
Neither stat's device, inode or size is interpreted on a nonregular result.
For a reached probe the read RAX bound comes from the existing `Honest`
contract. Its bytes come from the post-read mapping, not the file body.
-/
namespace FormLang.Stage2.HostedFile.Ingress
open ProofInbox (Path ReadCall observations Directory)
open ProofInbox.Metadata (Inputs Packet)
open LinuxMetadata (regular matchesFile)

def Regular (v : LinuxMetadata.Stat) := regular (v.reply.x.r 0) v.raw = true

def Opens (s : Packet) (m : Nat) := Regular s.input.path ∧ s.input.path.raw.size ≤ m

def HasFd (s : Packet) (m : Nat) := Opens s m ∧ s.input.opened.x.r 0 ≤ 2147483647

structure StatFits (v : LinuxMetadata.Stat) : Prop where
  rc : v.reply.x.r 0 < 2^64
  fields : Regular v → v.raw.id.1 < 2^64 ∧ v.raw.id.2 < 2^64 ∧ v.raw.size < 2^64

structure Fits (s : Packet) (m : Nat) : Prop where
  entry : StatFits s.input.path
  openRead : Opens s m → s.input.opened.x.r 0 < 2^64
  descriptor : HasFd s m → StatFits s.input.file
  close : HasFd s m → s.input.c.x.r 0 < 2^64

def Ready (e : Inputs) : Prop := ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m →
  Fits (e.packet q) m

private def snapshot (r : LinuxFile.Reply) (phys : Nat → Nat) : Reply where
  rc := r.x.r 0 % 2^64
  words i := r.x.m.mem (phys (LinuxPort.addr i)) % 2^64
  rc_lt := Nat.mod_lt _ (by decide)
  bounded _ _ := Nat.mod_lt _ (by decide)

/-- The stat maps are independent. Open and close use only the rc, and
neither return can supply any payload words to the caller. -/
def canonical (s : Packet) : ReadReplies :=
  let i := s.input
  ⟨snapshot i.path.reply i.path.phys, snapshot i.opened i.path.phys,
    snapshot i.file.reply i.file.phys, snapshot i.r i.before.phys, snapshot i.c i.after.phys⟩

structure StatView (v : LinuxMetadata.Stat) (r : Reply) : Prop where
  rc : r.rc = v.reply.x.r 0
  mode : r.fields.mode = v.raw.mode
  fields : Regular v → r.fields = v.raw

/-- Compare raw fields, never the two programs' guard bits. `last` is
inclusive on the Linux window, even on an aligned or empty input. -/
structure Packets (s : Packet) (m : Nat) (o : ReadReplies) : Prop where
  entry : StatView s.input.path o.entry
  openRead : Opens s m → o.openRead.rc = s.input.opened.x.r 0
  descriptor : HasFd s m → StatView s.input.file o.descriptor
  probe : s.passed → s.input.path.raw.size ≤ m → o.input.rc = s.input.r.x.r 0
  payload : s.passed → s.input.path.raw.size ≤ m → ∀ n ≤ s.input.path.raw.size + 1,
    bytes o.input.words 10000000 n = (s.input.before.octets s.input.r.x (s.input.path.raw.size/8)).take n
  close : HasFd s m → o.close.rc = s.input.c.x.r 0

variable {s : Packet} {o : ReadReplies} {e : Inputs} {world : Directory} {q : Path}
  {g : ProofGate.Ingress.Page} {d m : Nat} {a : Mem}

private theorem StatFits.view {v : LinuxMetadata.Stat} (h : StatFits v) :
    StatView v (snapshot v.reply v.phys) := by
  have mode : v.cell v.reply.x 3 % 2^64 % 2^32 = v.raw.mode :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 32 ≤ 64))
  refine ⟨Nat.mod_eq_of_lt h.rc,mode,fun reg => ?_⟩
  obtain ⟨dev,ino,size⟩ := h.fields reg
  change LinuxMetadata.Fields.mk (v.raw.id.1 % 2^64,v.raw.id.2 % 2^64)
    (v.cell v.reply.x 3 % 2^64 % 2^32) (v.raw.size % 2^64) = v.raw
  rw [Nat.mod_eq_of_lt dev,Nat.mod_eq_of_lt ino,mode,Nat.mod_eq_of_lt size]

private theorem take_words (a : Mem) (n k : Nat) (le : (n+7)/8 ≤ k) :
    bytes a 10000000 n = (octets a 10000000 k).take n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [bytes,octets,octets,HostPath.cells,HostPath.cells,List.range_add,List.map_append,
    LinuxPack.wire_append,List.take_append_of_le_length]
  change n ≤ (octets a 10000000 ((n+7)/8)).length
  rw [octets_length]; omega

/-- Every byte of a possibly short probe, including the possible extra
byte, is unchanged by the low-64 projection. No zero padding is needed. -/
theorem canonical_bytes (s : Packet) {n : Nat} (le : n ≤ s.input.path.raw.size + 1) :
    bytes (canonical s).input.words 10000000 n =
      (s.input.before.octets s.input.r.x (s.input.path.raw.size/8)).take n := by
  rw [take_words _ _ (s.input.path.raw.size/8+1) (by omega)]
  have low (v : Nat) : Backend.Rv64.le (v % 2^64) 8 = Backend.Rv64.le v 8 := LinuxPack.le_low v 8
  simp only [canonical,snapshot,octets,HostPath.cells,LinuxPack.wire,LinuxFile.Window.octets,
    LinuxFile.Window.words,LinuxFile.Window.cell,List.flatMap_map,low]

theorem Fits.packets (f : Fits (e.packet q) m) (call : ReadCall (observations e.env) e.path q d m)
    (h : e.Honest world) : Packets (e.packet q) m (canonical (e.packet q)) :=
  ⟨f.entry.view,fun yes => Nat.mod_eq_of_lt (f.openRead yes),fun fd => (f.descriptor fd).view,
    fun pass size => Nat.mod_eq_of_lt (h.replies call pass size).word,
    fun _ _ _ le => canonical_bytes _ le,fun fd => Nat.mod_eq_of_lt (f.close fd)⟩

private theorem StatView.fits {v : LinuxMetadata.Stat} {r : Reply} (h : StatView v r) :
    StatFits v := by
  refine ⟨h.rc ▸ r.rc_lt,fun reg => ?_⟩
  rw [← h.fields reg]
  exact ⟨r.bounded 54000 (by decide),r.bounded 54001 (by decide),r.bounded 54006 (by decide)⟩

theorem Packets.fits (p : Packets s m o) : Fits s m :=
  ⟨p.entry.fits,fun yes => p.openRead yes ▸ o.openRead.rc_lt,fun fd => (p.descriptor fd).fits,
    fun fd => p.close fd ▸ o.close.rc_lt⟩

/-- On a reached, honest request no other bounded packet family could
match the raw observations when the representation conditions fail. -/
theorem fits_iff (call : ReadCall (observations e.env) e.path q d m) (h : e.Honest world) :
    Fits (e.packet q) m ↔ ∃ o, Packets (e.packet q) m o :=
  ⟨fun f => ⟨_,f.packets call h⟩,fun ⟨_,p⟩ => p.fits⟩

theorem StatView.regular_iff {v : LinuxMetadata.Stat} {r : Reply} (h : StatView v r) :
    r.regular = true ↔ Regular v := by
  rw [Reply.regular,Regular, LinuxMetadata.regular_iff,LinuxMetadata.regular_iff,h.rc,h.mode]

theorem selected_iff : s.passed ∧ s.input.path.raw.size ≤ m ↔ HasFd s m ∧
    matchesFile s.input.path.raw (s.input.file.reply.x.r 0) s.input.file.raw = true := by
  simp only [Packet.passed,Bool.and_eq_true,decide_eq_true_eq,HasFd,Opens,Regular]
  exact ⟨fun ⟨⟨⟨entry,fd⟩,same⟩,size⟩ => ⟨⟨⟨entry,size⟩,fd⟩,same⟩,
    fun ⟨⟨⟨entry,size⟩,fd⟩,same⟩ => ⟨⟨⟨entry,fd⟩,same⟩,size⟩⟩

theorem Packets.accepted (p : Packets s m o) (call : ReadCall (observations e.env) e.path q d m)
    (r : Request g e q d m a) : Read.accepted (input a) o = true ↔ Opens s m := by
  rw [Read.accepted_iff,p.entry.regular_iff,Opens]
  refine and_congr_right fun reg => ?_
  change o.entry.fields.size ≤ a 50003 ∧
    (HostPacking.measure (a 50002) o.entry.fields.size (a 50004)).isSome = true ↔ _
  rw [p.entry.fields reg,r.data,r.width,r.limit]
  refine ⟨And.left,fun le => ⟨le,Option.isSome_iff_exists.mpr ?_⟩⟩
  obtain ⟨lo,hi,room,cap⟩ := call.bounds
  exact ⟨⟨s.input.path.raw.size,s.input.path.raw.size/8⟩,
    HostPacking.measure_exact.mpr ⟨by omega,.inl rfl,lo,hi,by dsimp; omega,by simp,rfl⟩⟩

/-- Precisely the guard for issuing a read. No descriptor observation is
needed on a failed open or an oversized entry. -/
theorem Packets.reached (p : Packets s m o) (call : ReadCall (observations e.env) e.path q d m)
    (r : Request g e q d m a) : Read.reached (input a) o = true ↔ s.passed ∧ s.input.path.raw.size ≤ m := by
  rw [Read.reached_iff,p.accepted call r,selected_iff,HasFd,and_assoc]
  refine and_congr_right fun entry => ?_
  rw [p.openRead entry]
  refine and_congr_right fun fd => ?_
  have file := p.descriptor ⟨entry,fd⟩
  simp only [Read.checked, Read.identified, matchesFile, Bool.and_eq_true, decide_eq_true_eq,
    file.regular_iff, LinuxMetadata.identical_iff, beq_iff_eq, and_assoc]
  exact and_congr_right fun reg => by rw [file.fields reg,p.entry.fields entry.1]

end FormLang.Stage2.HostedFile.Ingress
