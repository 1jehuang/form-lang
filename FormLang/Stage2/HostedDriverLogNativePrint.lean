import FormLang.Stage2.HostedDriverLogRun
import FormLang.Stage2.HostedDriverLogNativePacket

/-! The ordered byte payloads of slot 22's success report. The paths are
read without their terminators. Only the decimal packet comes from scratch
RAM. Neither the literal strings nor the contents of the fixed separator
words are postulated here. -/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes codes)
open HostPort.Log (text)
open ProofDriver (read read_at read_eq read_length)
open ProofJobs (Cells)

/-- Extra data needed for the nonempty physical print path. The two scans
and the freshly formatted packet are already accounted for by `LogReport`. -/
structure LogReady (file : Mem) (src dst : Bytes) : Prop where
  sourceNonempty : src ≠ []
  targetNonempty : dst ≠ []
  static : ∀ i, 3000 ≤ i → i ≤ 3004 → file i < 256
  elf : LogLiteral file 10
  bytes : LogLiteral file 141

variable {s t : St} {compiler file : Mem} {src dst bs : Bytes} {es : List Event}
  {e : Event} {a n id : Nat}

theorem LogPath.read_codes (p : LogPath file a bs) : read file a bs.length = codes bs := by
  have words := (HostPath.through_exact.mp p.words).2
  rw [show codes (bs ++ [0]) = codes bs ++ [0] from List.map_append] at words
  have data : SelfHost.At file a (codes bs ++ [0]) := by rw [← words]; exact read_at
  have path := read_eq (SelfHost.Stage1.At_append.mp data).1
  rw [codes, List.length_map] at path
  exact path

namespace Reporting

/-- The value of the logical service on one event. Both the checked packet
and the stack bound refer to the payload in that event's command snapshot. -/
structure Allowed (e : Event) : Prop where
  port : e.before 9999 = 2
  print : HostedProof.Print (e.before 9996) (text e) e
  bounds : HostPort.Print.Bounds (e.before 9996) (text e)
  short : (text e).length ≤ 32768

/-- The variable-size fourth packet is read at its occurrence. The other
seven are determined by the paths and the post-publication RAM alone. -/
def outputs (file : Mem) (src dst : Bytes) (decimal : Cells) : List Cells :=
  [codes src, read file 3001 4, codes dst, decimal, read file (file 1010) (file 2010),
    read file 3001 1, read file (file 1141) (file 2141), read file 3000 1]

private theorem allowed {m : Mem} (ev : LogEvent 2 m e)
    (bounds : HostPort.Print.Bounds (e.before 9996) (text e)) (short : e.before 9997 ≤ 32768) :
    Allowed e := by
  have p := ev.packet (.inl rfl)
  exact ⟨ev.port, ⟨ev.command, p.addr, p.len, p.dataAt, p.after⟩, bounds, p.len ▸ short⟩

/-- Exactly the conditions for using original file RAM, skipping the status
reset at 64 as well as all scratch words used by the report itself. -/
private structure Retained (file : Mem) (a n : Nat) : Prop where
  buffer : Buffer file a n
  size : n ≤ 32768
  stable : ∀ i, i < n → LogStable (a+i) ∧ a+i ≠ 64

private theorem Retained.path (p : LogPath file a bs) (ne : bs ≠ []) : Retained file a bs.length := by
  have lo := p.lo
  have hi := p.hi
  have short := p.short
  refine ⟨⟨List.length_pos_iff.mpr ne, by omega, by unfold LinuxSeed.hostWords; omega, ?_⟩,
    by omega, ?_⟩
  · have atPath : SelfHost.At file a (codes bs) := by rw [← p.read_codes]; exact read_at
    intro i hit
    rw [atPath i (by rw [codes, List.length_map]; exact hit)]
    simp only [codes, List.getElem_map]
    exact UInt8.toNat_lt _
  · intro i _
    unfold LogStable
    omega

private theorem Retained.literal (lit : LogLiteral file id) :
    Retained file (file (1000+id)) (file (2000+id)) := by
  have := lit.lo
  exact ⟨lit.buffer, lit.size, fun i hi => ⟨lit.stable i hi, by omega⟩⟩

private theorem Retained.fixed (ready : LogReady file src dst)
    (lo : 3000 ≤ a) (pos : 0 < n) (hi : a+n ≤ 3005) : Retained file a n := by
  refine ⟨⟨pos, by omega, Nat.le_trans hi (by decide), ?_⟩, by omega, ?_⟩
  · exact fun i hit => ready.static (a+i) (by omega) (by omega)
  · intro i hit
    unfold LogStable
    omega

private theorem Retained.same (span : Retained file (e.before 9996) (e.before 9997))
    (ev : LogEvent 2 (success s compiler file).mem e) :
    text e = read file (e.before 9996) (e.before 9997) := by
  apply List.map_congr_left
  intro i hit
  obtain ⟨stable, nonstatus⟩ := span.stable i (List.mem_range.mp hit)
  exact (ev.frame _ stable).trans ((success_status s compiler file).2 _ nonstatus)

private theorem segment (logs : LogOnly 2 (success s compiler file).mem es)
    (spans : ∀ p ∈ es.map logPair, Retained file p.1 p.2) :
    (∀ ev ∈ es, Allowed ev) ∧ es.map text = (es.map logPair).map (fun p => read file p.1 p.2) := by
  have kept (ev : Event) (hit : ev ∈ es) : Retained file (ev.before 9996) (ev.before 9997) :=
    spans _ (List.mem_map_of_mem hit)
  constructor
  · intro ev hit
    have r := kept ev hit
    exact allowed (logs ev hit) (by rw [r.same (logs ev hit)]; exact r.buffer.bounds) r.size
  · rw [List.map_map]
    exact List.map_congr_left fun ev hit => (kept ev hit).same (logs ev hit)

private theorem decimal {m : Mem} (log : LogEvent 2 m e) (packet : DecimalPacket e) : Allowed e := by
  have hi := packet.hi
  have lo := packet.lo
  have buf : Buffer e.before 3010 (e.before 9997) :=
    ⟨by omega, by omega, by unfold LinuxSeed.hostWords; omega, packet.bytes⟩
  apply allowed log _ (by omega)
  rw [text, packet.addr]
  exact buf.bounds

end Reporting

namespace LogReport
open Reporting
variable (h : LogReport s compiler file src dst t es) (ready : LogReady file src dst)
include h ready

private theorem checked : (∀ ev ∈ es, Allowed ev) ∧
    ∃ d ∈ es, DecimalPacket d ∧ es.map text = outputs file src dst (text d) := by
  obtain ⟨front, d, back, rfl, head, dec, tail⟩ := h.packets
  have logs := List.forall_mem_append.mp h.logs
  have first := List.forall_mem_append.mp logs.1
  obtain ⟨frontOK, frontText⟩ := segment first.1 (by
    rw [head]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact Retained.path h.source ready.sourceNonempty
    · exact Retained.fixed ready (by decide) (by decide) (by decide)
    · exact Retained.path h.output ready.targetNonempty)
  obtain ⟨backOK, backText⟩ := segment logs.2 (by
    rw [tail]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Retained.literal ready.elf
    · exact Retained.fixed ready (by decide) (by decide) (by decide)
    · exact Retained.literal ready.bytes
    · exact Retained.fixed ready (by decide) (by decide) (by decide))
  have hit : d ∈ front ++ [d] ++ back := List.mem_append_left _ (List.mem_append_right _ (.head _))
  refine ⟨?_, d, hit, dec, ?_⟩
  · intro ev mem
    rcases List.mem_append.mp mem with left | right
    · rcases List.mem_append.mp left with start | middle
      · exact frontOK ev start
      · cases List.mem_singleton.mp middle
        exact decimal (h.logs _ hit) dec
    · exact backOK ev right
  · rw [List.map_append, List.map_append, frontText, backText, head, tail]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, outputs,
      h.source.read_codes, h.output.read_codes]

/-- Every one of the eight occurrences has a nonempty, byte-exact print
payload, including the temporary decimal packet. -/
theorem print (hit : e ∈ es) : Allowed e := (h.checked ready).1 _ hit

/-- Packet order, including the very bytes read from temporary storage. -/
theorem texts : ∃ d ∈ es, DecimalPacket d ∧ es.map text = outputs file src dst (text d) :=
  (h.checked ready).2

end LogReport
end FormLang.Stage2.HostedDriver
