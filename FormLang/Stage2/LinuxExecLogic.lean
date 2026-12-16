import FormLang.Stage2.LinuxExecCheckers
import FormLang.Stage2.LinuxExecStage
import FormLang.Stage2.ProofLogicGuestSound

/-! Source-bound Linux proof jobs. The preflight and source relations are
independent checks of spelling, order, labels and frame correspondence,
not assumptions of a successful proof. A report uses the verified ELF's
actual entry address, byte memory and decoded x86 instructions. Different
jobs can be staged separately. We do not claim that the host performed
this replay, ran later jobs after failure or correctly implemented staging. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed ProofSource
open SelfHost (At)
open LogicCheck (Frame base)
open Hardware.MemoryAccess (Ram)

variable {bs : Bytes} {frame : Frame} {v : Nat} {xs : List Bound} {ws : List Frame}

/-- An observed bit on this exact input frame. Neither a source run nor
a desired frame-preservation or termination property is built into entry. -/
def Observed (bs : Bytes) (id : Nat) (frame : List Nat) (v : Nat) : Prop :=
  ∃ w x, Entry w x ∧ At (view w x).mem base frame ∧ Reports bs id w x v

/-- A concrete call on any job that has passed the non-checker guards.
This includes a job which rejects. The result is the ledger's actual bit. -/
theorem verified_logic_job {prev a j} (ok : verify bs = true)
    (ready : ProofLogic.Ready prev a frame j) (ram : Ram) :
    let x := stage Staging.window (Staging.initial ram) base frame
    Entry Staging.window x ∧ At (view Staging.window x).mem base frame ∧
      Checks bs 13 LogicGuest.program Staging.window x frame (j.check prev) := by
  obtain ⟨_,_,arena,_⟩ := ready.guest.1
  obtain ⟨entry,input⟩ := Staging.input (Nat.le_trans arena.span (by decide)) arena.words ram
  rw [ready.bit]
  exact ⟨entry,input,verified_logic ok entry ready.guest input⟩

theorem verified_logic_observed_iff (ok : verify bs = true) (framed : LogicGuest.Framed frame) :
    Observed bs 13 frame v ↔ (LogicCheck.check frame).toNat = v := by
  constructor
  · rintro ⟨_,_,entry,input,out⟩
    exact (((verified_logic ok entry framed input).reports_iff ok v).mp out).symm
  · intro eq
    obtain ⟨_,_,arena,_⟩ := framed.1
    obtain ⟨entry,input⟩ := Staging.input (Nat.le_trans arena.span (by decide)) arena.words (fun _ => 0)
    exact ⟨_,_,entry,input,((verified_logic ok entry framed input).reports_iff ok v).mpr eq.symm⟩

/-- Source-bound acceptance of precisely the ordered list of logic jobs.
A missing frame, failed preflight or spurious bit cannot establish this. -/
theorem verified_logic_jobs_iff (ok : verify bs = true) :
    ProofLogic.check xs ws = true ↔ ProofLogic.preflight xs ws = true ∧
      ∀ f ∈ ws, Observed bs 13 f 1 := by
  rw [ProofLogic.check_split]
  apply and_congr_right
  intro ready
  apply forall_congr'
  intro f
  apply forall_congr'
  intro hit
  rw [verified_logic_observed_iff ok (ProofLogic.preflight_frame ready hit),Bool.toNat_eq_one]

/-- Recover the *original* declaration, before use expansion or induction,
from the job stream and the Linux observations, for all interpretations. -/
theorem verified_logic_sound {ι : Type u} {large files p} {d : Decl} {q : Logic}
    (ok : verify bs = true) (src : ProofGate.From large files p)
    (ready : ProofLogic.preflight p.assigned ws = true) (runs : ∀ f ∈ ws, Observed bs 13 f 1)
    (mem : d ∈ p.source.decls) (rule : d.rule = .logic q) :
    ∃ f prior j own, ProofGate.LogicPosition p ws d q f prior j ∧
      LogicSource.parse q.goal q.tactics = some (j.claim,j.inductOn,own) ∧ Observed bs 13 f 1 ∧
      ∀ (M : LogicCheck.Interpretation ι) (a : LogicLedger.Assignment), LogicLedger.denotes M a j.claim := by
  have pass := (verified_logic_jobs_iff ok).mpr ⟨ready,runs⟩
  have form := (ProofLogic.check_form_iff.mp pass).2
  obtain ⟨f,prior,j,own,pos,parsed,_,valid⟩ :=
    src.logic_sound (ι := ι) ready (fun f hit => .inl (form f hit)) mem rule
  refine ⟨f,prior,j,own,pos,parsed,runs f ?_,valid⟩
  obtain ⟨_,_,_,_,hit,_⟩ := pos
  exact List.mem_of_getElem? hit

private theorem affine_words {f : AffineCheck.Frame} (bound : f.Bounded) :
    ∀ n ∈ f.words, n < 2^64 := by
  have c := bound.2.1
  have t := bound.2.2.2
  simp only [AffineCheck.Frame.words, List.forall_mem_cons, List.forall_mem_append,
    Isa.assemble, List.forall_mem_flatMap, List.forall_mem_map]
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro op _
    cases op with
    | li d v => intro n h; have := v.isLt; simp [AffineCheck.Op.instr,Isa.encode] at h; omega
    | add d a b => intro n h; simp [AffineCheck.Op.instr,Isa.encode] at h; omega
  · intro term _
    cases term with
    | lit v => intro n h; have := v.isLt; simp [AffineCheck.Term.words] at h; omega
    | input r => intro n h; simp [AffineCheck.Term.words] at h; omega

/-- The same source-bound equation for all input banks, in either direction.
`verified_affine_iff` works for every permitted staging. Here we additionally
construct one such staging from source correspondence alone. -/
theorem verified_affine_observed_iff {line image f} (ok : verify bs = true)
    (src : AffineSource.Source line image f) :
    Observed bs 15 f.words 1 ↔
      ∀ b, AffineCheck.run f.code b f.out = AffineCheck.rhs f.terms b := by
  constructor
  · rintro ⟨_,_,entry,input,out⟩
    exact (verified_affine_iff ok entry src.bounded input).mp out
  · intro eq
    have room := (AffineSource.layout ((AffineSource.parse_iff ..).mpr src)).2.2.2
    obtain ⟨entry,input⟩ := Staging.input (Nat.le_trans room (by decide))
      (affine_words src.bounded) (fun _ => 0)
    exact ⟨_,_,entry,input,(verified_affine_iff ok entry src.bounded input).mpr eq⟩

/-- Slot 15 on the exact line and image, with no parse-success assumption. -/
theorem verified_affine_source_iff (ok : verify bs = true) (line image : List Nat) :
    AffineSource.accept line image = true ↔
      ∃ f, AffineSource.Source line image f ∧ Observed bs 15 f.words 1 := by
  rw [AffineSource.accept_iff]
  exact exists_congr fun _ => and_congr_right fun src => (verified_affine_observed_iff ok src).symm

/-- A one-to-one, in-order match. The list of frames cannot be populated
with a successful run on some unrelated equation or input image. -/
def AffineJobs (bs : Bytes) (image : List Nat) : List (List Nat) → List (List Nat) → Prop
  | [], [] => True
  | line :: ls, raw :: rest =>
    (∃ f, AffineSource.Source line image f ∧ f.words = raw ∧ Observed bs 15 raw 1) ∧
      AffineJobs bs image ls rest
  | _, _ => False

theorem verified_equations_iff {image ls frames} (ok : verify bs = true) :
    ProofGate.checkEquations image ls frames = true ↔ AffineJobs bs image ls frames := by
  induction ls generalizing frames with
  | nil => cases frames <;> simp [ProofGate.checkEquations,AffineJobs]
  | cons l ls ih =>
    cases frames with
    | nil => simp [ProofGate.checkEquations,AffineJobs]
    | cons raw rest =>
      rw [ProofGate.checkEquations,AffineJobs]
      cases parsed : AffineSource.parse l image with
      | none => simp [← AffineSource.parse_iff,parsed]
      | some f =>
        by_cases eq : f.words = raw
        · subst raw
          have bit := (verified_affine_observed_iff ok ((AffineSource.parse_iff ..).mp parsed)).trans
            (AffineSource.check_iff_equation parsed).symm
          simp [← AffineSource.parse_iff,parsed,bit,ih]
        · simp [← AffineSource.parse_iff,parsed,eq]

/-- Replace both checker decisions in the replay verifier with observations
of *the same* verified Linux seed. All other checks are retained. -/
theorem verified_replay_iff {large files s t} (ok : verify bs = true) :
    ProofGate.replay large files s t = true ↔
      ∃ p, ProofGate.From large files p ∧ t.count = p.n ∧
        ProofJobs.decode large t.count t.bytes = some p.emit ∧ s.source = p.source.program ∧
        (s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664) ∧
        AffineJobs bs s.image (ProofGate.equations p) t.affine ∧
        ProofLogic.preflight p.assigned t.logic = true ∧ (∀ f ∈ t.logic, Observed bs 13 f 1) ∧
        ProofTerms.check large s (ProofTerms.lines p) t.terms = true := by
  rw [ProofGate.replay_iff]
  constructor
  · rintro ⟨p,src,pass⟩
    obtain ⟨ready,logic⟩ := (verified_logic_jobs_iff ok).mp pass.logic
    exact ⟨p,src,pass.count,(pass.wire src).1,pass.program,pass.spans,
      (verified_equations_iff ok).mp pass.affine,ready,logic,pass.terms⟩
  · rintro ⟨p,src,count,wire,program,spans,affine,ready,logic,terms⟩
    refine ⟨p,src,count,?_,program,spans,(verified_equations_iff ok).mpr affine,
      (verified_logic_jobs_iff ok).mpr ⟨ready,logic⟩,terms⟩
    obtain ⟨_,plan⟩ := src
    rw [count] at wire
    exact plan.wire.mp wire

end FormLang.Stage2.LinuxExec
