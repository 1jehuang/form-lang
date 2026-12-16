import FormLang.Stage2.ProofDriverStatus
import FormLang.Stage2.LinuxExecLogic

/-! Extracting the replay transcript. All three component streams are
projections of one traversal, including when two declarations have the same
payload or frame. `corresponds` is an explicit, independently executable
source-parser cut. It does not call any of the three proof checkers. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs ProofSource

/-- Filter in traversal order, retaining multiplicity. -/
def select (kind : Nat) (js : List Job) := js.filter fun j => j.kind == kind

def frames (h : RAM) (io : Ports) (kind : Nat) :=
  (select kind (run h io).seen).map (frame h io)

/-- A transcript records only *reached* parsers. It is used for replay on
complete walks. No supplied list of good checkers can replace observations. -/
def transcript (h : RAM) (io : Ports) (lang : Nat) : ProofGate.Transcript :=
  ⟨lang :: ((snapshot h).source ++ 0 :: jobBytes h),h 12004,
    frames h io 4,frames h io 5,(frames h io 3).head?⟩

def matchesAffine (h : RAM) (io : Ports) (j : Job) : Bool :=
  (AffineSource.parse j.text (snapshot h).image).any (fun f => f.words == frame h io j)

/-- No check of acceptance or claimed result. In particular the logic
preflight includes correspondence of the labels on the erased graph, and
the term preflight compares against the exact expansion of all quotes. -/
def corresponds (h : RAM) (io : Ports) (p : Plan) : Bool :=
  let t := transcript h io p.emit.language
  (select 5 (run h io).seen).all (matchesAffine h io) &&
    ProofLogic.preflight p.assigned t.logic &&
    ProofTerms.preflight (large (h 12012)) (snapshot h) (ProofTerms.lines p) t.terms

structure Corresponds (h : RAM) (io : Ports) (p : Plan) : Prop where
  affine : ∀ j ∈ select 5 (run h io).seen, matchesAffine h io j = true
  logic : ProofLogic.preflight p.assigned (frames h io 4) = true
  terms : ProofTerms.preflight (large (h 12012)) (snapshot h) (ProofTerms.lines p)
    (frames h io 3).head? = true

variable {h : RAM} {io : Ports} {p : Plan} {big : Bool} {files : ProofGate.Files}
  {kind : Nat} {js : List Job} {j : Job} {w : Cells}

theorem corresponds_iff : corresponds h io p = true ↔ Corresponds h io p := by
  simp only [corresponds,transcript,Bool.and_eq_true,List.all_eq_true]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩,fun c => ⟨⟨c.affine,c.logic⟩,c.terms⟩⟩

theorem selected : j ∈ select kind js ↔ j ∈ js ∧ j.kind = kind := by
  simp [select]

theorem selected_frame (hit : w ∈ frames h io kind) :
    ∃ j ∈ (run h io).seen, j.kind = kind ∧ frame h io j = w := by
  obtain ⟨j,inJobs,rfl⟩ := List.mem_map.mp hit
  exact ⟨j,(selected.mp inJobs).1,(selected.mp inJobs).2,rfl⟩

theorem affine_match_iff : matchesAffine h io j = true ↔
    ∃ f, AffineSource.Source j.text (snapshot h).image f ∧ f.words = frame h io j := by
  simp [matchesAffine,Option.any_eq_true,AffineSource.parse_iff]

private theorem group_select (ds : List Decl) : select 5 (group ds) = [] ∧
    select 4 (group ds) = [] ∧ select 3 (group ds) = group ds := by
  cases ds <;> simp [group,select]

private theorem special_select (xs : List Bound) :
    (select 5 (xs.filterMap Bound.special)).map Job.text =
      ((xs.map Bound.decl).filter (fun d => d.rule == .affine)).map Decl.line ∧
    select 4 (xs.filterMap Bound.special) = (xs.filterMap ProofLogic.project).map
      (fun a => Job.mk 4 [a.name] (a.proof.payload a.premises)) ∧
    select 3 (xs.filterMap Bound.special) = [] := by
  unfold select
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih
    cases rule : x.decl.rule <;> simp [Bound.special,ProofLogic.project,rule,a,b,c]

/-- The ordering in `ProofGate` is derived from the job generator, not
part of the parser cut. A term declaration never generates another slot 11. -/
theorem projection (src : ProofGate.From big files p) :
    ProofGate.equations p = (select 5 p.emit.jobs).map Job.text ∧
    select 4 p.emit.jobs = (p.assigned.filterMap ProofLogic.project).map
      (fun a => Job.mk 4 [a.name] (a.proof.payload a.premises)) ∧
    select 3 p.emit.jobs = group (ProofTerms.lines p) := by
  obtain ⟨_,plan⟩ := src
  obtain ⟨a,b,c⟩ := special_select p.assigned
  obtain ⟨x,y,z⟩ := group_select (terms p.assigned)
  have distribute (n : Nat) (xs ys : List Job) : select n (xs ++ ys) = select n xs ++ select n ys :=
    List.filter_append xs ys
  simp only [ProofGate.equations,←plan.scope.cover,Plan.emit,jobs,distribute,x,y,z,
    List.append_nil,List.nil_append,a,b,c,ProofTerms.lines,and_self]

/-- Even with interleaving, there is either exactly the one grouped frame
or none, and every affine/logic frame occurs in source order. -/
theorem projections (src : ProofGate.From big files p) (input : Input h p.emit)
    (ok : verdict h io = 1) :
    let seen := (run h io).seen
    ProofGate.equations p = (select 5 seen).map Job.text ∧
    frames h io 4 = (p.assigned.filterMap ProofLogic.project).map
      (fun a => frame h io ⟨4,[a.name],a.proof.payload a.premises⟩) ∧
    frames h io 3 = if (ProofTerms.lines p).isEmpty then [] else
      [frame h io ⟨3,(ProofTerms.lines p).map Decl.name,ProofTerms.text (ProofTerms.lines p)⟩] := by
  obtain ⟨a,b,c⟩ := projection src
  have eq := (input.all (verdict_iff.mp ok)).1
  simp only [frames,eq,b,c,List.map_map,Function.comp_def,group]
  split <;> exact ⟨a,trivial,rfl⟩

/-- One-to-one positional decomposition for the affine component. Unlike
an existential membership check this does not identify repeated frames. -/
theorem equations_split :
    ProofGate.checkEquations (snapshot h).image (js.map Job.text) (js.map (frame h io)) = true ↔
    (∀ j ∈ js, matchesAffine h io j = true) ∧
    (∀ j ∈ js, AffineCheck.checkFrame (frame h io j) = true) := by
  induction js with
  | nil => simp [ProofGate.checkEquations]
  | cons j js ih =>
    rw [List.map_cons,List.map_cons,ProofGate.checkEquations,List.forall_mem_cons,List.forall_mem_cons]
    cases eq : AffineSource.parse j.text (snapshot h).image with
    | none => simp [matchesAffine,eq]
    | some f =>
      simp only [Bool.and_eq_true,ih,matchesAffine,eq,Option.any_some]
      exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

end FormLang.Stage2.ProofDriver
