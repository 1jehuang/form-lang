import FormLang.Stage2.TermParserGuestLinux
import FormLang.Stage2.TermParserGuestEntry
import FormLang.Stage2.ProofDriver

/-!
# Staging and observation for the actual slot 10 call

The caller supplies the exact text, NUL and three counted spans. Image
word widths follow from native RAM. The postcondition uses the count
returned by the guest, not a count supplied by a semantic parser. This is
the private Linux call boundary, not a proof of the host reset service or
of a provenance claim about the snapshot bytes.
-/
namespace FormLang.Stage2.TermParserGuest
open SelfHost SelfHost.Stage1
open TermQuote (Snapshot)
open TermSource (Bytes textLimit)
open LinuxExec (Entry view)
open LinuxSeed

variable {w : LinuxExec.Window} {x : LinuxExec.State} {m : TermKernel.Mode}
  {snap : Snapshot} {text : Bytes}

/-- Nothing in the data condition assumes an internally well-formed span:
non-emptiness and proper image/source/payload shape, when needed, are the
responsibility of the snapshot code. -/
theorem native_input (entry : Entry w x)
    (profile : (view w x).mem 524284 = 524288 ↔ m = .hosted)
    (span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text)
    (data : At (view w x).mem 524288 (packet text snap))
    (room : 524288 + (packet text snap).length ≤ 2300000) :
    Input (view w x).mem m snap text := by
  refine ⟨profile,span,?_,data,room⟩
  intro v hit
  have inside : v ∈ packet text snap := by
    unfold packet spans ProofDriver.counted
    exact List.mem_append_right _ (List.mem_append_left _ (.tail _ hit))
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp inside
  rw [← data i hi]
  exact entry.rel.mword (Nat.lt_trans (show 524288+i < 2300000 by omega) (by decide))

/-- The slice that the caller reads after the module returns. -/
def publication (mem : Mem) := ProofDriver.read mem 1048576 (mem 524287)

theorem publication_eq {mem mem' : Mem} {ws : Bytes} (same : ProofDriver.Same mem mem')
    (data : At mem' 1048576 ws) (length : mem' 524287 = ws.length)
    (room : ws.length ≤ 1048577) : publication mem = ws := by
  have stored := At_frame (m' := mem) data fun i _ hi => same i (by unfold guestWords; omega)
  rw [publication,same _ (by decide),length,ProofDriver.read_eq stored]

theorem frame_room {f : TermSource.Frame} (h : TermSource.Parsed m (TermQuote.expand snap) text f) :
    f.words.length ≤ 1048577 := by
  obtain ⟨_,wire,cap,len⟩ := h.extent
  have bound : m.limit ≤ 524288 := by cases m <;> decide
  have size := congrArg List.length wire
  rw [List.length_cons] at size
  omega

end FormLang.Stage2.TermParserGuest

namespace FormLang.Stage2.ProofDriver
open Artifact (Bytes)
open ProofJobs (Job)
open LinuxSeed
open LinuxExec (Entry view Steps returnIP)
open SelfHost SelfHost.Stage1

/-- Only actual parser calls are constrained. A skipped checker or unrelated
parser need not have a return observation. The slot is selected by the
caller's own kind-to-slot map, and guest entry and exit agree on the whole
native arena. -/
def TermParserCalls (bs : Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j ∈ (run h io).seen, j.kind = 3 → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (parserInput h j) ∧ TermParserGuest.Safe (view w x) ∧
    address bs (parser j.kind) = some (imageBase+start) ∧ Steps bs w.env start x returnIP y n ∧
    Same (parsed h io j) (view w y).mem

variable {bs : Bytes} {h : RAM} {io : Ports} {j : Job}

private theorem profile_term (b : Bool) : ProofTerms.mode b = .hosted ↔ b = true := by
  cases b <;> simp [ProofTerms.mode]

private theorem budget_term (b : Bool) : TermSource.textLimit (ProofTerms.mode b) = ProofJobs.budget b := by
  cases b <;> rfl

/-- The grouped term job is staged with the job's real bytes, not a
separately supplied source buffer. -/
theorem term_parser_input {w x} (entry : Entry w x) (same : Same (view w x).mem (parserInput h j))
    (bound : header h = true) (valid : j.valid (large (h 12012)) = true) (kind : j.kind = 3) :
    TermParserGuest.Input (view w x).mem (ProofTerms.mode (large (h 12012))) (snapshot h) j.text := by
  have eq : packet (snapshot h) j = TermParserGuest.packet j.text (snapshot h) := by
    rw [packet,ite_eq_left kind]; rfl
  have room := packet_room bound valid
  apply TermParserGuest.native_input entry
  · rw [same _ (by decide),parser_fresh.selected,profile_term,large,beq_iff_eq]
  · simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨pos,cap⟩ := valid.1.1.2.2.2.2.2
    rw [ite_eq_left kind] at cap
    refine ⟨List.length_pos_iff.mp pos,by rw [budget_term]; exact cap,?_⟩
    intro zero
    have bad := List.all_eq_true.mp valid.2 0 zero
    contradiction
  · rw [← eq]
    exact At_frame parser_fresh.input fun i _ hi => same i (Nat.lt_trans hi (Nat.lt_trans room (by decide)))
  · rw [← eq]; exact Nat.le_of_lt room

/-- A caller-visible zero diagnostic suffices. No bound on the published
length, checker invocation or gate replay is used here. -/
theorem TermParserCalls.named (calls : TermParserCalls bs h io) (verified : verify bs = true)
    (bound : header h = true) (valid : j.valid (large (h 12012)) = true)
    (seen : j ∈ (run h io).seen) (kind : j.kind = 3) (status : parsed h io j 524286 = 0) :
    ∃ s u : TermParserGuest.St,
      TermParserGuest.Input s.mem (ProofTerms.mode (large (h 12012))) (snapshot h) j.text ∧
      TermParserGuest.Success TermParserGuest.B.entry s u ∧ Same (parsed h io j) u.mem := by
  obtain ⟨w,x,start,n,y,entry,same,safe,addr,run,out⟩ := calls j seen kind
  rw [kind] at addr
  obtain ⟨u,success,agrees⟩ := TermParserGuest.verified_success verified entry safe addr run
    ((out _ (by decide)).symm.trans status)
  exact ⟨_,u,term_parser_input entry same bound valid kind,success,
    fun i hi => (out i hi).trans (agrees i hi)⟩

theorem term_publication (kind : j.kind = 3) : frame h io j = TermParserGuest.publication (parsed h io j) := by
  rw [frame,src,kind,ite_eq_right (by decide)]; rfl

end FormLang.Stage2.ProofDriver
