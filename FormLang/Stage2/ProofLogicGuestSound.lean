import FormLang.Stage2.ProofLogicGuest
import FormLang.Stage2.ProofGate

/-! From actual checker observations back to the byte-level claim of each
logical declaration. We still independently check the source, the ordered
imports and the correspondence witness. A raw success bit by itself cannot
authenticate the claim. `ProofGate.replay` is a verification model, not a
claim that the host performed this replay. -/
namespace FormLang.Stage2.ProofLogic
open Isa SelfHost AffineGuest Backend.Rv64 LogicCheck LogicLedger ProofSource

variable {xs : List Bound} {ws : List Frame} {prev : Earlier} {a : Input} {w : Frame} {j : Job}

/-- On acceptance *all* matching entry states work. The reverse direction
uses a concrete staging, so a missing or impossible entry cannot make it true. -/
theorem check_execution_iff : check xs ws = true ↔ preflight xs ws = true ∧
    ∀ w ∈ ws, ∀ {s : MSt} {gp x}, At s.mem base w → Rel gp window s x → Execution w s gp x 1 := by
  constructor
  · intro pass
    obtain ⟨ok,each⟩ := check_split.mp pass
    refine ⟨ok,?_⟩
    intro w hit s gp x input rel
    have run := execute (preflight_frame ok hit) input rel
    rw [each w hit] at run
    exact run
  · rintro ⟨ok,all⟩
    apply check_decoded_iff.mpr
    refine ⟨ok,?_⟩
    intro w hit
    have rel := related (preflight_frame ok hit)
    exact ⟨_,_,_,staged w,rel,(all w hit (staged w) rel).decoded⟩

/-- Observed executions suffice for source soundness. In particular we do
not assume an accepted earlier ledger, and may independently use a Form or
byte-decoded RV64 run for each dependency. -/
theorem check_of_runs (ok : preflight xs ws = true)
    (runs : ∀ w ∈ ws, FormObserved w 1 ∨ DecodedObserved w 1) : check xs ws = true := by
  apply check_split.mpr
  refine ⟨ok,?_⟩
  intro w hit
  have frame := preflight_frame ok hit
  apply Bool.toNat_eq_one.mp
  exact (runs w hit).elim (form_observed_iff frame).mp (decoded_observed_iff frame).mp

universe u
variable {ι : Type u}

/-- The original, unexpanded claim, even when the position uses earlier
jobs or proves two induction obligations rather than its claim directly. -/
theorem Ready.sound (ready : Ready prev a w j) (ok : preflight xs ws = true)
    (runs : ∀ w ∈ ws, FormObserved w 1 ∨ DecodedObserved w 1) {i : Nat}
    (src : (xs.filterMap project)[i]? = some a) (frame : ws[i]? = some w) :
    Checked ι prev a w j := by
  have pass := check_of_runs ok runs
  obtain ⟨_,k,checked⟩ := (check_frames (ι := ι) pass).2 src frame
  obtain ⟨_,_,parsed,_⟩ := ready.statement
  obtain ⟨_,_,same,_⟩ := checked.statement
  have claim : j.claim = k.claim := congrArg Prod.fst (Option.some.inj (parsed.symm.trans same))
  refine ⟨ready.toLinked,ready.bit.trans ((check_split.mp pass).2 _ (List.mem_of_getElem? frame)),?_⟩
  rw [claim]
  exact checked.valid

end FormLang.Stage2.ProofLogic

namespace FormLang.Stage2.ProofGate
open ProofJobs ProofSource Isa SelfHost AffineGuest Backend.Rv64 NativeBootstrap
open ProofLogic (preflight FormObserved DecodedObserved Execution)
open LogicCheck (Frame Interpretation)
open LogicLedger (Earlier Assignment denotes)

variable {large : Bool} {files : Files} {p : Plan} {ws : List Frame} {d : Decl} {q : Logic}

/-- Keep the mandatory tag-4 wire job, both byte slices, the generated
certificate and the indexed frame together. `i` counts only logic jobs. -/
def LogicPosition (p : Plan) (ws : List Frame) (d : Decl) (q : Logic)
    (w : Frame) (prior : Earlier) (j : LogicLedger.Job) : Prop :=
  ∃ (gs : List Cells) (i : Nat), Job.mk 4 [d.name] (q.payload gs) ∈ p.emit.jobs ∧
    (p.assigned.filterMap ProofLogic.project)[i]? = some ⟨d.name,q,gs⟩ ∧ ws[i]? = some w ∧
    ProofLogic.elaborate prior ⟨d.name,q,gs⟩ w = some j ∧ ProofLogic.Ready prior ⟨d.name,q,gs⟩ w j

/-- Source files to the exact checker runs, before knowing whether any
proof will succeed. The frame producer is not trusted or assumed correct. -/
theorem From.logic_job (src : From large files p) (ok : preflight p.assigned ws = true)
    (mem : d ∈ p.source.decls) (rule : d.rule = .logic q) :
    ∃ w prior j, LogicPosition p ws d q w prior j ∧
      Execution w (initialForm w) GP_VA (initialTarget w) (j.check prior).toNat := by
  obtain ⟨_,plan⟩ := src
  obtain ⟨_,_,cut⟩ := List.mem_iff_append.mp mem
  obtain ⟨gs,hit,_,wire⟩ := plan.required cut
  rw [rule] at wire
  have present : ProofLogic.Input.mk d.name q gs ∈ p.assigned.filterMap ProofLogic.project :=
    List.mem_filterMap.mpr ⟨_,hit,by simp [ProofLogic.project,rule]⟩
  obtain ⟨i,addr⟩ := List.getElem?_of_mem present
  have inside : i < ws.length := by
    rw [← (ProofLogic.preflight_at ok).1]; exact (List.getElem?_eq_some_iff.mp addr).choose
  have frame := List.getElem?_eq_getElem inside
  obtain ⟨prior,j,made,ready,run⟩ := ProofLogic.preflight_execute ok addr frame
  exact ⟨_,prior,j,⟨gs,i,wire,addr,frame,made,ready⟩,run⟩

universe u
variable {ι : Type u}

/-- Any genuine accepting observations on all the bound jobs imply the
meaning of each original declaration for all interpretations and ledger
assignments. No success premise about `ProofLogic.check` or `replay`. -/
theorem From.logic_sound (src : From large files p) (ok : preflight p.assigned ws = true)
    (runs : ∀ w ∈ ws, FormObserved w 1 ∨ DecodedObserved w 1)
    (mem : d ∈ p.source.decls) (rule : d.rule = .logic q) :
    ∃ w prior j own, LogicPosition p ws d q w prior j ∧
      LogicSource.parse q.goal q.tactics = some (j.claim,j.inductOn,own) ∧
      Execution w (initialForm w) GP_VA (initialTarget w) 1 ∧
      ∀ (M : Interpretation ι) (a : Assignment), denotes M a j.claim := by
  obtain ⟨w,prior,j,pos,run⟩ := src.logic_job ok mem rule
  obtain ⟨gs,i,wire,addr,frame,made,ready⟩ := pos
  have checked := ready.sound (ι := ι) ok runs addr frame
  obtain ⟨own,_,parsed,_⟩ := checked.statement
  rw [checked.ledger] at run
  exact ⟨w,prior,j,own,⟨gs,i,wire,addr,frame,made,ready⟩,parsed,run,checked.valid⟩

/-- At the full replay boundary, replace the logic verifier with source
guards and actual executions, without losing the exact count, decoded job
stream, snapshot bounds or other proof modes. -/
theorem replay_execution_iff {s : TermQuote.Snapshot} {t : Transcript} :
    replay large files s t = true ↔
      ∃ p, From large files p ∧ t.count = p.n ∧ decode large t.count t.bytes = some p.emit ∧
        s.source = p.source.program ∧
        (s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664) ∧
        checkEquations s.image (equations p) t.affine = true ∧
        preflight p.assigned t.logic = true ∧
        (∀ w ∈ t.logic, ∀ {st : MSt} {gp x}, At st.mem LogicCheck.base w →
          Rel gp window st x → Execution w st gp x 1) ∧
        ProofTerms.check large s (ProofTerms.lines p) t.terms = true := by
  rw [replay_iff]
  constructor
  · rintro ⟨p,src,pass⟩
    obtain ⟨ready,runs⟩ := ProofLogic.check_execution_iff.mp pass.logic
    exact ⟨p,src,pass.count,(pass.wire src).1,pass.program,pass.spans,pass.affine,ready,runs,pass.terms⟩
  · rintro ⟨p,src,count,wire,program,spans,affine,ready,runs,terms⟩
    refine ⟨p,src,count,?_,program,spans,affine,ProofLogic.check_execution_iff.mpr ⟨ready,runs⟩,terms⟩
    obtain ⟨_,plan⟩ := src
    rw [count] at wire
    exact plan.wire.mp wire

end FormLang.Stage2.ProofGate
