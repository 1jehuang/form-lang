import FormLang.Stage2.ProofSourceLex

/-! Program/proof separation for the two normalized sections. In particular
program bytes are not reconstructed from tokens. A raw Sys input with
trailing linebreaks roundtrips byte for byte. -/
namespace FormLang.Stage2.ProofSource
open ProofJobs

structure Source where
  body : List Cells
  imported : List Decl
  locals : List Decl
  deriving DecidableEq

def Source.decls (s : Source) := s.imported ++ s.locals

def Source.program (s : Source) := [10].intercalate s.body

def Source.language (s : Source) :=
  if token (s.body.headD []) = ascii "registers" then 2 else 1

def Source.sections (s : Source) :=
  ([10].intercalate (s.imported.map Decl.line),
   [10].intercalate (s.body ++ s.locals.map Decl.line))

def allowed (x : Nat) := decide (9 ≤ x ∧ x ≤ 13 ∨ 32 ≤ x ∧ x ≤ 127)

def opcode (x : Nat) := decide (48 ≤ x ∧ x ≤ 57) || (ascii "AFILMPRSTW").contains x

def Source.programOK (s : Source) : Bool :=
  s.language == 2 || s.program.isEmpty ||
    (s.program.any opcode && s.program.all (fun c => space c || opcode c))

def importOK (d : Decl) := d.rule == .term && !d.line.contains 64

def rows (xs : Cells) := if xs.isEmpty then [] else xs.splitOn 10

def ordinary (row : Cells) := !declaration row

def spanOK (large : Bool) (imp root : Cells) : Bool :=
  decide (imp.length + root.length ≤ budget large ∧ root.length ≤ 131072) &&
    imp.all allowed && root.all allowed

def Source.valid (s : Source) : Bool :=
  s.programOK && s.imported.all importOK && decide (s.decls.map Decl.name).Nodup

/-- All declarations share the same namespace, including the imports. -/
def parse (large : Bool) (imp root : Cells) : Option Source := do
  if !(spanOK large imp root) then none else
  let imported ← (rows imp).mapM read
  let body := (rows root).takeWhile ordinary
  let locals ← ((rows root).dropWhile ordinary).mapM read
  let s := Source.mk body imported locals
  if s.valid then some s else none

private theorem map_read {ls ds} : List.mapM read ls = some ds ↔
    ls = ds.map Decl.line ∧ ∀ d ∈ ds, read d.line = some d := by
  induction ls generalizing ds with
  | nil => cases ds <;> simp
  | cons row ls ih =>
    rw [List.mapM_cons]
    constructor
    · intro ok
      obtain ⟨d, head, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ds, rest, e⟩ := Option.bind_eq_some_iff.mp tail
      cases e
      obtain ⟨rfl, all⟩ := ih.mp rest
      have eq := (read_exact head).2.1
      rw [List.map_cons,eq,List.forall_mem_cons]
      exact ⟨rfl,by rwa [eq],all⟩
    · rintro ⟨eq,all⟩
      cases ds with
      | nil => contradiction
      | cons d ds =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨hd,tl⟩ := List.forall_mem_cons.mp all
        rw [hd, ih.mpr ⟨rfl,tl⟩]
        rfl

theorem rows_exact (xs : Cells) : [10].intercalate (rows xs) = xs := by
  unfold rows
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]; rfl
  · exact List.intercalate_splitOn _

/-- Independent boundary conditions. No hypothesis of a successful
splitting algorithm, and no room to choose a shorter proof suffix. -/
structure Parsed (large : Bool) (imp root : Cells) (s : Source) : Prop where
  span : spanOK large imp root = true
  valid : s.valid = true
  dependencies : rows imp = s.imported.map Decl.line
  partition : rows root = s.body ++ s.locals.map Decl.line
  ordinaryRows : ∀ row ∈ s.body, ordinary row = true
  declared : ∀ d ∈ s.decls, read d.line = some d

theorem parse_iff {large imp root s} : parse large imp root = some s ↔ Parsed large imp root s := by
  constructor
  · intro ok
    unfold parse at ok
    split at ok <;> try contradiction
    rename_i span
    obtain ⟨imps,impOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ds,dsOk,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨impRows,impRead⟩ := map_read.mp impOk
    obtain ⟨localRows,localRead⟩ := map_read.mp dsOk
    dsimp only at ok
    split at ok <;> try contradiction
    cases ok
    refine ⟨by simpa using span,by assumption,impRows,?_,List.all_eq_true.mp List.all_takeWhile,?_⟩
    · rw [←localRows,List.takeWhile_append_dropWhile]
    · exact List.forall_mem_append.mpr ⟨impRead,localRead⟩
  · intro h
    obtain ⟨im,loc⟩ := List.forall_mem_append.mp h.declared
    have boundary : (s.locals.map Decl.line).takeWhile ordinary = [] ∧
        (s.locals.map Decl.line).dropWhile ordinary = s.locals.map Decl.line := by
      cases eq : s.locals with
      | nil => simp
      | cons d ds =>
        have first := (read_exact (loc d (by simp [eq]))).1
        simp [ordinary,first]
    have i := map_read.mpr ⟨h.dependencies, im⟩
    have j := (map_read (ls := s.locals.map Decl.line)).mpr ⟨rfl,loc⟩
    unfold parse
    simp only [h.span,Bool.not_true, Bool.false_eq_true, ↓reduceIte,i,h.partition,
      List.takeWhile_append_of_pos h.ordinaryRows,List.dropWhile_append_of_pos h.ordinaryRows,
      boundary.1,boundary.2,List.append_nil,j]
    exact ite_eq_left h.valid

variable {large : Bool} {imp root : Cells} {s : Source}

theorem Parsed.exact (ok : Parsed large imp root s) : s.sections = (imp,root) := by
  rw [Source.sections,←ok.dependencies,←ok.partition,rows_exact,rows_exact]

theorem Parsed.unique (ok : Parsed large imp root s) {t} (ok' : Parsed large imp root t) : s = t :=
  Option.some.inj ((parse_iff.mpr ok).symm.trans (parse_iff.mpr ok'))

theorem Parsed.imports (ok : Parsed large imp root s) :
    ∀ d ∈ s.imported, d.rule = .term ∧ 64 ∉ d.line := by
  simpa [Source.valid,importOK,List.all_eq_true] using (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok.valid).1).2

theorem Parsed.names (ok : Parsed large imp root s) : (s.decls.map Decl.name).Nodup :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok.valid).2

theorem Parsed.no_proofs (ok : Parsed large imp root s) (none : s.locals = []) : s.program = root := by
  simpa [Source.sections,none,Source.program] using congrArg Prod.snd ok.exact

theorem Parsed.erase (ok : Parsed large imp root s) {other otherImp otherRoot}
    (ok' : Parsed large otherImp otherRoot other)
    (same : (rows root).takeWhile ordinary = (rows otherRoot).takeWhile ordinary) :
    s.program = other.program ∧ s.language = other.language := by
  have body {a b t} (p : Parsed large a b t) : (rows b).takeWhile ordinary = t.body := by
    rw [p.partition,List.takeWhile_append_of_pos p.ordinaryRows]
    cases e : t.locals with
    | nil => simp
    | cons d ds =>
      have first := (read_exact (p.declared d (by simp [Source.decls,e]))).1
      simp [ordinary,first]
  rw [body ok,body ok'] at same
  simp [Source.program,Source.language,same]

end FormLang.Stage2.ProofSource
