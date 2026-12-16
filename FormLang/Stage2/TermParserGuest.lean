import FormLang.Stage2.TermParserGuestCheck
import FormLang.Stage2.TermParserGuestDriver
import FormLang.Stage2.TermParserGuestGrammar
import FormLang.Stage2.TermParserGuestLex
import FormLang.Stage2.TermParserGuestReflect
import FormLang.Stage2.TermParserGuestSnapshot

/-!
# From an actual slot 10 return to the term source binding

The publication is the slice read using the returned length. A successful
parser return needs no successful checker, parser correspondence test,
well-formed snapshot, or input tape. `Safe` concerns ordinary additions
only. On the observed Linux execution `checkAdds_iff` and `safe_iff` give
both a finite check and an exact native characterization of this condition.
-/
namespace FormLang.Stage2.TermParserGuest
open TermSource (Bytes Parsed textLimit)
open TermQuote (Snapshot expand)
open SelfHost (At)
open LinuxExec (Entry view Steps returnIP)
open LinuxSeed

variable {m : TermKernel.Mode} {snap : Snapshot} {text : Bytes} {s u : St}

/-- The exact action words, their extent, and the declaration count are
all outputs of the successful execution of `parse.form`. -/
theorem parsed (input : Input s.mem m snap text) (ok : Success B.entry s u) :
    ∃ f, Parsed m (expand snap) text f ∧ At u.mem 1048576 f.words ∧
      u.mem 524287 = f.words.length ∧ u.mem 524285 = f.declared := by
  obtain ⟨a,init,started⟩ := entry input
  obtain ⟨b,lexed,scan⟩ := lexer started (ok.after init)
  obtain ⟨c,copied,saved⟩ := snapshot scan.start lexed
  obtain ⟨d,setup,ready⟩ := begin_parse scan saved
  exact grammar_frame reflect ready (copied.after setup)

theorem observed {mem : Mem} (input : Input s.mem m snap text) (ok : Success B.entry s u)
    (same : ProofDriver.Same mem u.mem) :
    ∃ f, Parsed m (expand snap) text f ∧ publication mem = f.words ∧
      mem 524287 = f.words.length ∧ mem 524285 = f.declared := by
  obtain ⟨f,source,data,len,count⟩ := parsed input ok
  exact ⟨f,source,publication_eq same data len (frame_room source),
    (same _ (by decide)).trans len,(same _ (by decide)).trans count⟩

variable {bs : Artifact.Bytes} {w : LinuxExec.Window} {x y : LinuxExec.State} {start n : Nat}

/-- Only slot entry data, the staged packet, the arithmetic condition,
and a verified return with zero diagnostic. No other RAM is prescribed. -/
theorem native_parsed (verified : verify bs = true) (atEntry : Entry w x)
    (safe : Safe (view w x)) (profile : (view w x).mem 524284 = 524288 ↔ m = .hosted)
    (span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text)
    (data : At (view w x).mem 524288 (packet text snap))
    (room : 524288 + (packet text snap).length ≤ 2300000)
    (addr : address bs 10 = some (imageBase+start)) (run : Steps bs w.env start x returnIP y n)
    (status : (view w y).mem 524286 = 0) :
    let mem := (view w y).mem
    ∃ f, Parsed m (expand snap) text f ∧ publication mem = f.words ∧
      mem 524287 = f.words.length ∧ mem 524285 = f.declared := by
  obtain ⟨u,ok,same⟩ := verified_success verified atEntry safe addr run status
  exact observed (native_input atEntry profile span data room) ok same

variable {big : Bool} {ds : ProofTerms.Lines}

/-- Bind exactly the words returned by slot 10 to the job's original
LF-joined text and the three counted spans staged with it. -/
theorem native_preflight (verified : verify bs = true) (atEntry : Entry w x)
    (safe : Safe (view w x))
    (profile : (view w x).mem 524284 = 524288 ↔ ProofTerms.mode big = .hosted)
    (span : ProofTerms.text ds ≠ [] ∧ (ProofTerms.text ds).length ≤ textLimit (ProofTerms.mode big) ∧
      0 ∉ ProofTerms.text ds)
    (data : At (view w x).mem 524288 (packet (ProofTerms.text ds) snap))
    (room : 524288 + (packet (ProofTerms.text ds) snap).length ≤ 2300000)
    (addr : address bs 10 = some (imageBase+start)) (run : Steps bs w.env start x returnIP y n)
    (status : (view w y).mem 524286 = 0) :
    ProofTerms.preflight big snap ds (some (publication (view w y).mem)) = true := by
  obtain ⟨f,source,words,_⟩ := native_parsed verified atEntry safe profile span data room addr run status
  exact ProofTerms.preflight_some_iff.mpr ⟨f,fun eq => span.1 (by rw [eq]; rfl),source,words.symm⟩

end FormLang.Stage2.TermParserGuest

namespace FormLang.Stage2.ProofDriver
open ProofSource (Plan group)
open ProofJobs (Job)

variable {bs : Artifact.Bytes} {h : RAM} {io : Ports} {big : Bool} {files : ProofGate.Files}
  {p : Plan} {j : Job}

/-- A single reached job, even if the caller goes on to reject it. -/
theorem TermParserCalls.publication (calls : TermParserCalls bs h io) (verified : LinuxSeed.verify bs = true)
    (bound : header h = true) (valid : j.valid (large (h 12012)) = true)
    (seen : j ∈ (run h io).seen) (kind : j.kind = 3) (status : parsed h io j 524286 = 0) :
    ∃ f, TermSource.Parsed (ProofTerms.mode (large (h 12012))) (TermQuote.expand (snapshot h)) j.text f ∧
      frame h io j = f.words ∧ parsed h io j 524287 = f.words.length ∧ parsed h io j 524285 = f.declared := by
  obtain ⟨_,_,input,ok,same⟩ := calls.named verified bound valid seen kind status
  rw [term_publication kind]
  exact TermParserGuest.observed input ok same

/-- The term field of `Corresponds` follows from execution, not from a
comparison supplied by an auditor. No slot 10 call is required when the
plan has no term declarations. -/
theorem TermParserCalls.preflight (calls : TermParserCalls bs h io) (verified : LinuxSeed.verify bs = true)
    (src : ProofGate.From big files p) (input : Input h p.emit) (ok : verdict h io = 1) :
    ProofTerms.preflight (large (h 12012)) (snapshot h) (ProofTerms.lines p)
      (frames h io 3).head? = true := by
  rw [(projections src input ok).2.2]
  split
  · rename_i empty
    exact ProofTerms.preflight_none_iff.mpr (List.isEmpty_iff.mp empty)
  · rename_i nonempty
    let job : Job := ⟨3,(ProofTerms.lines p).map ProofSource.Decl.name,ProofTerms.text (ProofTerms.lines p)⟩
    have sel : job ∈ select 3 p.emit.jobs := by
      rw [(projection src).2.2,group,ite_eq_right nonempty]
      exact .head _
    have accepted := verdict_iff.mp ok
    obtain ⟨seen,pre⟩ := (input.all accepted).2 job (selected.mp sel).1
    have valid := List.all_eq_true.mp (consumed accepted).2.valid job seen
    obtain ⟨f,source,words,_⟩ := calls.publication verified input.bounded valid seen rfl
      (precheck_iff.mp pre).2.1
    exact ProofTerms.preflight_some_iff.mpr ⟨f,fun eq => nonempty (List.isEmpty_iff.mpr eq),source,words.symm⟩

end FormLang.Stage2.ProofDriver
