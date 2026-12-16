import FormLang.Stage2.ProofScope

/-! Module job generation for the hosted pipeline. The relative order of
both classes of declarations is preserved. The wire stream is checked
separately from the bytes used to compute it. -/
namespace FormLang.Stage2.ProofSource
open ProofJobs

/-- A use imports only the earlier target, even if that target itself
required a use. The proof remains a distinct earlier job. -/
def premise (g : Cells) := 40 :: (g ++ [41,32,45,62,32])

def Logic.statement (p : Logic) (gs : List Cells) := gs.flatMap premise ++ p.goal

def Logic.script (p : Logic) (gs : List Cells) :=
  gs.flatMap (fun _ => ascii "intro;") ++ p.tactics

def Logic.payload (p : Logic) (gs : List Cells) :=
  p.statement gs ++ 10 :: p.script gs

def Bound.special (x : Bound) : Option Job :=
  match x.decl.rule with
  | .term => none
  | .affine => some ⟨5,[x.decl.name],x.decl.line⟩
  | .logic p => some ⟨4,[x.decl.name],p.payload x.premises⟩

def Bound.term (x : Bound) : Option Decl :=
  match x.decl.rule with
  | .term => some x.decl
  | _ => none

def terms (xs : List Bound) := xs.filterMap Bound.term

def group (ds : List Decl) : List Job :=
  if ds.isEmpty then [] else [⟨3,ds.map Decl.name,[10].intercalate (ds.map Decl.line)⟩]

def jobs (xs : List Bound) := xs.filterMap Bound.special ++ group (terms xs)

/-- The guest makes a preliminary check against the original line size
before it knows the expanded logic job length. The final size, length of
each expanded job, NUL guards and framing are checked by the reader. -/
def headroom (cursor : Nat) : List Bound → Bool
  | [] => true
  | x :: xs =>
    match x.special with
    | none => headroom cursor xs
    | some j => decide (cursor + x.decl.line.length + x.decl.name.length + 3 ≤ 1048576) &&
        headroom (cursor + j.heading.length + j.text.length + 2) xs

structure Plan where
  source : Source
  assigned : List Bound
  deriving DecidableEq

def Plan.emit (p : Plan) : Module :=
  ⟨p.source.language,p.source.program,jobs p.assigned⟩

def Plan.n (p : Plan) := p.source.decls.length

def Plan.room (p : Plan) := headroom (p.source.program.length + 2) p.assigned

def build (large : Bool) (imp root : Cells) : Option Plan := do
  let s ← parse large imp root
  let xs ← prepare [] s.decls
  let p := Plan.mk s xs
  if p.room && p.emit.valid large p.n then some p else none

structure Planned (large : Bool) (imp root : Cells) (p : Plan) : Prop where
  parsed : Parsed large imp root p.source
  scope : Scoped [] p.source.decls p.assigned
  room : p.room = true
  valid : p.emit.valid large p.n = true

variable {large : Bool} {imp root : Cells} {p : Plan}

theorem build_iff : build large imp root = some p ↔ Planned large imp root p := by
  unfold build
  constructor
  · intro ok
    obtain ⟨s,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨xs,a,ok⟩ := Option.bind_eq_some_iff.mp ok
    have parsed := parse_iff.mp h
    have scope := (prepare_iff (prior := []) (by simpa using parsed.names)).mp a
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i accepted
    cases ok
    exact ⟨parsed,scope,(Bool.and_eq_true_iff.mp accepted).1,(Bool.and_eq_true_iff.mp accepted).2⟩
  · intro ok
    have resolved := (prepare_iff (prior := []) (by simpa using ok.parsed.names)).mpr ok.scope
    rw [parse_iff.mpr ok.parsed]
    change (do
      let xs ← prepare [] p.source.decls
      let q := Plan.mk p.source xs
      if q.room && q.emit.valid large q.n then some q else none) = some p
    rw [resolved]
    exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨ok.room,ok.valid⟩)

private theorem group_names (ds : List Decl) :
    (group ds).flatMap Job.names = ds.map Decl.name := by
  cases ds <;> simp [group]

theorem jobs_perm (xs : List Bound) :
    ((jobs xs).flatMap Job.names).Perm ((xs.map Bound.decl).map Decl.name) := by
  simp only [jobs,List.flatMap_append,group_names,terms]
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : x.decl.rule with
    | term =>
      simp only [List.filterMap_cons,Bound.special,Bound.term,h,List.map_cons]
      exact List.perm_middle.trans (ih.cons _)
    | affine | logic =>
      simp only [List.filterMap_cons,Bound.special,Bound.term,h,List.map_cons,
        List.flatMap_cons,List.cons_append,List.nil_append]
      exact ih.cons _

theorem Planned.names (h : Planned large imp root p) :
    (p.emit.jobs.flatMap Job.names).Perm (p.source.decls.map Decl.name) := by
  rw [←h.scope.cover]
  exact jobs_perm p.assigned

theorem Planned.complete (h : Planned large imp root p) :
    (p.emit.jobs.flatMap Job.names).Nodup ∧ count p.emit.jobs = p.n ∧
    ∀ d ∈ p.source.decls, ∃ j ∈ p.emit.jobs, d.name ∈ j.names := by
  refine ⟨h.names.nodup_iff.mpr h.parsed.names,?_,?_⟩
  · simpa [count,Plan.n] using h.names.length_eq
  · intro d hd
    exact List.mem_flatMap.mp (h.names.symm.subset (List.mem_map.mpr ⟨d,hd,rfl⟩))

/-- No permutation of written jobs or forgery of the name list is allowed
at handoff, even if the resulting count is unchanged. -/
theorem Planned.wire (h : Planned large imp root p) {raw} :
    decode large p.n raw = some p.emit ↔ raw = p.emit.bytes := by
  rw [decode_iff, and_iff_right h.valid]

theorem Planned.one (h : Planned large imp root p) {q} (h' : Planned large imp root q) : p = q :=
  Option.some.inj ((build_iff.mpr h).symm.trans (build_iff.mpr h'))

theorem Planned.terms (h : Planned large imp root p) :
    ProofSource.terms p.assigned = p.source.decls.filter (fun d => d.rule == .term) := by
  rw [←h.scope.cover]
  unfold ProofSource.terms
  generalize p.assigned = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases r : x.decl.rule <;> simp [Bound.term,r,ih]

theorem Planned.required {front d tail} (h : Planned large imp root p)
    (pos : p.source.decls = front ++ d :: tail) :
    ∃ gs, Bound.mk d gs ∈ p.assigned ∧ Resolved front.reverse d.rule gs ∧
      match d.rule with
      | .term => d ∈ ProofSource.terms p.assigned
      | .affine => Job.mk 5 [d.name] d.line ∈ p.emit.jobs
      | .logic proof => Job.mk 4 [d.name] (proof.payload gs) ∈ p.emit.jobs := by
  have scope := h.scope
  rw [pos] at scope
  obtain ⟨gs,mem,ok⟩ := scope.at_decl
  refine ⟨gs,mem,by simpa using ok,?_⟩
  cases rule : d.rule with
  | term => exact List.mem_filterMap.mpr ⟨_,mem,by simp [Bound.term,rule]⟩
  | affine | logic =>
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,mem,by simp [Bound.special,rule]⟩)

end FormLang.Stage2.ProofSource
