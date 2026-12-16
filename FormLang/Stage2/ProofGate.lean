import FormLang.Stage2.ProofImports
import FormLang.Stage2.ProofLogic
import FormLang.Stage2.ProofTerms
import FormLang.Stage2.AffineSourceGuest

/-!
A source-bound replay of the mandatory proof stream. The evidence is data:
module bytes and count, action frames, and a single snapshot. No Boolean
from the producer, logical claim, import graph or semantic certificate is
assumed. Order within each frame class is fixed by the module. This models
acceptance, not trap delivery or the first diagnostic. In particular, it is
an independent verifier of observed data, not a proof that the production
guest implements every verifier here.
-/
namespace FormLang.Stage2.ProofGate
open ProofJobs ProofSource
open TermQuote (Snapshot)

abbrev Files := List ProofImports.File

def plan (large : Bool) (files : Files) : Option Plan := do
  let (imp,root) ← ProofImports.resolve large files
  build large imp root

inductive From (large : Bool) (files : Files) (p : Plan) : Prop where
  | intro {imp root} : ProofImports.Resolved large files imp root →
      Planned large imp root p → From large files p

variable {large : Bool} {p : Plan} {files : Files}

theorem plan_iff : plan large files = some p ↔ From large files p := by
  constructor
  · intro h
    obtain ⟨⟨imp,root⟩,resolved,prepared⟩ := Option.bind_eq_some_iff.mp h
    exact .intro (ProofImports.resolve_iff.mp resolved) (build_iff.mp prepared)
  · rintro ⟨resolved,planned⟩
    rw [plan,ProofImports.resolve_iff.mpr resolved]
    exact build_iff.mpr planned

theorem From.unique {q} (h : From large files p) (k : From large files q) : p = q :=
  Option.some.inj ((plan_iff.mpr h).symm.trans (plan_iff.mpr k))

structure Transcript where
  bytes : Cells
  count : Nat
  logic : List Cells
  affine : List Cells
  terms : Option Cells

/-- One frame for each and only each affine declaration. -/
def equations (p : Plan) :=
  (p.source.decls.filter (fun d => d.rule == .affine)).map Decl.line

def checkEquations (image : Cells) : List Cells → List Cells → Bool
  | [], [] => true
  | line :: ls, raw :: ws =>
    match AffineSource.parse line image with
    | none => false
    | some f => f.words == raw && AffineCheck.checkFrame raw && checkEquations image ls ws
  | _, _ => false

variable {image : Cells} {ls ws : List Cells}

theorem equations_sound (ok : checkEquations image ls ws = true) :
    ls.length = ws.length ∧ ∀ l ∈ ls, AffineSource.accept l image = true ∧
      ∃ f, AffineSource.Source l image f ∧ f.words ∈ ws := by
  induction ls generalizing ws with
  | nil => cases ws <;> simp_all [checkEquations]
  | cons l ls ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [checkEquations] at ok
      split at ok <;> try contradiction
      rename_i f parsed
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨rfl,pass⟩,rest⟩ := ok
      obtain ⟨len,valid⟩ := ih rest
      refine ⟨congrArg Nat.succ len,?_⟩
      intro line h
      rcases List.mem_cons.mp h with rfl | later
      · exact ⟨by rw [AffineSource.accept,parsed]; exact pass,
          f,(AffineSource.parse_iff ..).mp parsed,.head _⟩
      obtain ⟨yes,g,src,mem⟩ := valid line later
      exact ⟨yes,g,src,.tail _ mem⟩

def check (large : Bool) (p : Plan) (s : Snapshot) (t : Transcript) : Bool :=
  t.count == p.n && t.bytes == p.emit.bytes && s.source == p.source.program &&
    decide (s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664) &&
    checkEquations s.image (equations p) t.affine && ProofLogic.check p.assigned t.logic &&
    ProofTerms.check large s (ProofTerms.lines p) t.terms

/-- Raw source snapshots to verdict. -/
def replay (large : Bool) (files : Files) (s : Snapshot) (t : Transcript) : Bool :=
  (plan large files).any fun p => check large p s t

structure Passed (large : Bool) (p : Plan) (s : Snapshot) (t : Transcript) : Prop where
  count : t.count = p.n
  bytes : t.bytes = p.emit.bytes
  program : s.source = p.source.program
  spans : s.image.length ≤ 524288 ∧ s.source.length ≤ 131072 ∧ s.payload.length ≤ 241664
  affine : checkEquations s.image (equations p) t.affine = true
  logic : ProofLogic.check p.assigned t.logic = true
  terms : ProofTerms.check large s (ProofTerms.lines p) t.terms = true

variable {s : Snapshot} {t : Transcript}

theorem check_iff : check large p s t = true ↔ Passed large p s t := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩; exact ⟨a,b,c,d,e,f,g⟩
  · rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩

theorem replay_iff : replay large files s t = true ↔ ∃ p, From large files p ∧ Passed large p s t := by
  simp only [replay,←plan_iff,←check_iff]
  cases plan large files <;> simp

theorem Passed.wire (h : Passed large p s t) (root : From large files p) :
    decode large t.count t.bytes = some p.emit ∧ t.count = p.source.decls.length ∧
      (p.emit.jobs.flatMap Job.names).Perm (p.source.decls.map Decl.name) ∧
      (p.emit.jobs.flatMap Job.names).Nodup := by
  obtain ⟨_,ok⟩ := root
  rw [h.count]
  exact ⟨ok.wire.mpr h.bytes,rfl,ok.names,ok.complete.1⟩

theorem Passed.equation (h : Passed large p s t) {d} (mem : d ∈ p.source.decls)
    (rule : d.rule = .affine) : AffineSource.accept d.line s.image = true ∧
      ∃ f, AffineSource.Source d.line s.image f ∧ f.words ∈ t.affine :=
  (equations_sound h.affine).2 d.line (List.mem_map.mpr ⟨d,
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr rule⟩,rfl⟩)

universe u
variable {ι : Type u}

theorem Passed.logical (h : Passed large p s t) (root : From large files p)
    {d} {claim : Logic} (mem : d ∈ p.source.decls) (rule : d.rule = .logic claim) :
    ∃ gs j, ∃ w ∈ t.logic, ∃ prior,
      Job.mk 4 [d.name] (claim.payload gs) ∈ p.emit.jobs ∧
      ProofLogic.Linked prior ⟨d.name,claim,gs⟩ w j ∧
      ∀ (M : LogicCheck.Interpretation ι) (a : LogicLedger.Assignment),
        LogicLedger.denotes M a j.claim := by
  obtain ⟨_,ok⟩ := root
  obtain ⟨_,_,position⟩ := List.mem_iff_append.mp mem
  obtain ⟨gs,hit,_,job⟩ := ok.required position
  rw [rule] at job
  obtain ⟨j,w,hw,prior,link,valid⟩ := ProofLogic.source_sound (ι := ι) h.logic hit rule
  exact ⟨gs,j,w,hw,prior,job,link,valid⟩

theorem Passed.term (h : Passed large p s t) (root : From large files p)
    {d} (mem : d ∈ p.source.decls) (rule : d.rule = .term) :
    ∃ i : Nat, ∃ f table, (ProofTerms.lines p)[i]? = some d ∧
      ProofTerms.Run large s (ProofTerms.lines p) t.terms f table ∧
      ∃ a entry, f.rows[i]? = some a ∧ table[i]? = some entry ∧
        TermSource.Line d.line a ∧ a.name = d.name ∧ a.kind = entry.kind ∧
        TermKernel.Certified entry ∧
        ¬ TermKernel.Conv entry.target (.pi (.sort 0) (.var 1)) ∧
        (a.kind = .thm → TermKernel.Typing [] entry.target (.sort 0) ∧
          TermKernel.Typing [] entry.witness entry.target) := by
  obtain ⟨_,ok⟩ := root
  have hit : d ∈ ProofTerms.lines p := by
    rw [ProofTerms.lines,ok.terms]
    exact List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr rule⟩
  rcases ProofTerms.check_iff.mp h.terms with ⟨none,_⟩ | ⟨f,table,run⟩
  · rw [none] at hit; contradiction
  obtain ⟨i,pos⟩ := List.getElem?_of_mem hit
  exact ⟨i,f,table,pos,run,run.row ok pos⟩

end FormLang.Stage2.ProofGate
