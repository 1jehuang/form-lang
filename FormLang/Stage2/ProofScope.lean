import FormLang.Stage2.ProofSource

/-! Ordered name resolution in the normalized module. The lookup table
contains *only* earlier logical statements, never an elaborated implication,
the current theorem, an affine result or a dependent definition. -/
namespace FormLang.Stage2.ProofSource
open ProofJobs

def Decl.fact (d : Decl) : Option (Cells × Cells) :=
  match d.rule with
  | .logic p => some (d.name, p.goal)
  | _ => none

/-- The trie is represented extensionally, newest declaration first. -/
def fetch (prior : List Decl) (n : Cells) := (prior.filterMap Decl.fact).lookup n

def Earlier (prior : List Decl) (n g : Cells) : Prop :=
  ∃ line p, Decl.mk n line (.logic p) ∈ prior ∧ g = p.goal

private theorem absent {prior : List Decl} {n : Cells} (h : n ∉ prior.map Decl.name) :
    fetch prior n = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair hp
  obtain ⟨d,mem,eq⟩ := List.mem_filterMap.mp hp
  unfold Decl.fact at eq
  split at eq <;> try contradiction
  cases eq
  exact bne_iff_ne.mpr (fun e => h (List.mem_map.mpr ⟨d,mem,e.symm⟩))

theorem fetch_iff {prior : List Decl} {n g : Cells} (ok : (prior.map Decl.name).Nodup) :
    fetch prior n = some g ↔ Earlier prior n g := by
  induction prior with
  | nil => simp [fetch,Earlier]
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at ok
    have step : Earlier (d :: ds) n g ↔
        (∃ line p, Decl.mk n line (.logic p) = d ∧ g = p.goal) ∨ Earlier ds n g := by
      simp only [Earlier, List.mem_cons, or_and_right, exists_or]
    rw [step,←ih ok.2]
    obtain ⟨a,b,r⟩ := d
    cases r with
    | term | affine => simp [fetch,List.filterMap_cons,Decl.fact]
    | logic p =>
      by_cases hn : n = a
      · subst n
        have miss := absent (n := a) ok.1
        rw [miss]
        simp [fetch,Decl.fact,and_assoc,eq_comm]
      · simp [fetch,Decl.fact,hn,List.lookup_cons,beq_eq_false_iff_ne.mpr hn]

inductive Dependencies (prior : List Decl) : List Cells → List Cells → Prop where
  | nil : Dependencies prior [] []
  | cons {n ns g gs} : Earlier prior n g → Dependencies prior ns gs →
      Dependencies prior (n :: ns) (g :: gs)

variable {prior : List Decl} {names goals : List Cells}

theorem dependencies_iff (ok : (prior.map Decl.name).Nodup) :
    names.mapM (fetch prior) = some goals ↔ Dependencies prior names goals := by
  constructor
  · induction names generalizing goals with
    | nil => simp; rintro rfl; exact .nil
    | cons n ns ih =>
      rw [List.mapM_cons]
      intro h
      obtain ⟨g,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨gs,tl,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .cons ((fetch_iff ok).mp hd) (ih tl)
  · intro h
    induction h with
    | nil => rfl
    | cons hd _ ih => rw [List.mapM_cons,(fetch_iff ok).mpr hd,ih]; rfl

theorem Dependencies.length (h : Dependencies prior names goals) : goals.length = names.length := by
  induction h <;> simp_all

theorem Dependencies.lookup (h : Dependencies prior names goals) {n} (hn : n ∈ names) :
    ∃ g ∈ goals, Earlier prior n g := by
  induction h with
  | nil => contradiction
  | @cons a ns g gs hd _ ih =>
    rcases List.mem_cons.mp hn with rfl | h
    · exact ⟨g,.head _,hd⟩
    · obtain ⟨x,hx,prev⟩ := ih h
      exact ⟨x,.tail _ hx,prev⟩

/-- The guest adds each statement length to the original goal length
before inserting parentheses and implications. All lengths are positive. -/
def fits (p : Logic) (gs : List Cells) : Prop :=
  gs.length < 8192 ∧ p.goal.length + (gs.map List.length).sum ≤ 131072

instance (p : Logic) (gs) : Decidable (fits p gs) := by unfold fits; infer_instance

def resolve (prior : List Decl) (r : Rule) : Option (List Cells) :=
  match r with
  | .term | .affine => some []
  | .logic p => do
    let gs ← p.uses.mapM (fetch prior)
    if fits p gs then some gs else none

def Resolved (prior : List Decl) (r : Rule) (gs : List Cells) : Prop :=
  match r with
  | .term | .affine => gs = []
  | .logic p => Dependencies prior p.uses gs ∧ fits p gs

theorem resolve_iff {r} (ok : (prior.map Decl.name).Nodup) :
    resolve prior r = some goals ↔ Resolved prior r goals := by
  cases r with
  | term | affine => simp [resolve,Resolved,eq_comm]
  | logic p =>
    rw [resolve,Resolved]
    change ((p.uses.mapM (fetch prior)).bind fun gs => if fits p gs then some gs else none) = _ ↔ _
    simp only [Option.bind_eq_some_iff,dependencies_iff ok]
    constructor
    · rintro ⟨gs,h,done⟩
      split at done <;> try contradiction
      cases done
      exact ⟨h,by assumption⟩
    · rintro ⟨h,b⟩
      exact ⟨goals,h,ite_eq_left b⟩

structure Bound where
  decl : Decl
  premises : List Cells
  deriving DecidableEq

def prepare (prior : List Decl) : List Decl → Option (List Bound)
  | [] => some []
  | d :: ds => do
    let gs ← resolve prior d.rule
    let rest ← prepare (d :: prior) ds
    some (⟨d,gs⟩ :: rest)

inductive Scoped : List Decl → List Decl → List Bound → Prop where
  | nil (prior : List Decl) : Scoped prior [] []
  | cons {prior : List Decl} {d : Decl} {ds gs rest} : Resolved prior d.rule gs → Scoped (d :: prior) ds rest →
      Scoped prior (d :: ds) (⟨d,gs⟩ :: rest)

variable {ds : List Decl} {xs : List Bound}

theorem prepare_iff (ok : ((prior.reverse ++ ds).map Decl.name).Nodup) :
    prepare prior ds = some xs ↔ Scoped prior ds xs := by
  induction ds generalizing prior xs with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons d ds ih =>
    have good : (((d :: prior).reverse ++ ds).map Decl.name).Nodup := by simpa using ok
    have uniq : (prior.map Decl.name).Nodup := by
      rw [List.map_append,List.map_reverse] at ok
      exact (List.reverse_perm _).nodup_iff.mp (List.nodup_append.mp ok).1
    rw [prepare]
    constructor
    · intro h
      obtain ⟨gs,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rest,tl,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact .cons ((resolve_iff uniq).mp hd) ((ih good).mp tl)
    · intro h
      cases h with
      | cons hd tl => rw [(resolve_iff uniq).mpr hd,(ih good).mpr tl]; rfl

theorem Scoped.cover (h : Scoped prior ds xs) : xs.map Bound.decl = ds := by
  induction h <;> simp_all

theorem Scoped.at_decl {front d tail} (h : Scoped prior (front ++ d :: tail) xs) :
    ∃ gs, Bound.mk d gs ∈ xs ∧ Resolved (front.reverse ++ prior) d.rule gs := by
  induction front generalizing prior xs with
  | nil => cases h with | cons hd _ => exact ⟨_,.head _,hd⟩
  | cons a as ih =>
    cases h with
    | cons _ tl =>
      obtain ⟨gs,mem,ok⟩ := ih tl
      exact ⟨gs,.tail _ mem,by simpa using ok⟩

end FormLang.Stage2.ProofSource
