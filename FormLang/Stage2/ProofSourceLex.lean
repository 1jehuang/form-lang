import FormLang.Stage2.ProofJobs

/-! Byte-level declaration dispatch on the normalized sections of
module.form. This models the algorithm, not execution of the trie or
loops. A successful scan accounts for every row, including declarations
later grouped into a single job. -/
namespace FormLang.Stage2.ProofSource
open ProofJobs

def ascii (s : String) := s.toList.map Char.toNat

def space (c : Nat) := decide (c ≤ 32)
def strip (xs : Cells) := xs.dropWhile space

def identChar (x : Nat) :=
  decide (x = 95 ∨ 48 ≤ x ∧ x ≤ 57 ∨ 65 ≤ x ∧ x ≤ 90 ∨ 97 ≤ x ∧ x ≤ 122)

def token (xs : Cells) := xs.takeWhile (!space ·)

def declaration (line : Cells) : Bool :=
  let key := token line
  key == ascii "def" || key == ascii "theorem"

/-- Header punctuation and dependency punctuation are checked by the same
name scanner. Numeric initials are permitted here, not in every subparser. -/
def readName (xs : Cells) (punct : Nat) : Option (Cells × Cells) :=
  let name := (strip xs).takeWhile identChar
  match strip ((strip xs).dropWhile identChar) with
  | c :: rest => if name ≠ [] ∧ c = punct then some (name,rest) else none
  | [] => none

private theorem span {α} (p : α → Bool) (l : List α) :
    l.takeWhile p ++ l.dropWhile p = l := List.takeWhile_append_dropWhile

private theorem split_strip (l : Cells) : l.takeWhile space ++ strip l = l := span _ _

theorem name_span {xs p n rest} (ok : readName xs p = some (n,rest)) :
    n ≠ [] ∧ n = (strip xs).takeWhile identChar ∧
    ∃ lead gap, xs = lead ++ n ++ gap ++ p :: rest := by
  unfold readName at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i c tail found
  split at ok <;> try contradiction
  rename_i good
  obtain ⟨ne, rfl⟩ := good
  cases ok
  refine ⟨ne,rfl, xs.takeWhile space, ((strip xs).dropWhile identChar).takeWhile space, ?_⟩
  rw [List.append_assoc,List.append_assoc,←found,split_strip,span,split_strip]

structure Logic where
  goal : Cells
  uses : List Cells
  tactics : Cells
  deriving DecidableEq

inductive Rule where
  | term | affine | logic (proof : Logic)
  deriving DecidableEq

structure Decl where
  name : Cells
  line : Cells
  rule : Rule
  deriving DecidableEq

/-- Split only leading use commands. Once another tactic is seen, the
remaining script including its semicolons is passed through. -/
def readUses : List Cells → Option (List Cells × Cells)
  | [] => none
  | part :: parts =>
    let t := strip part
    if t.isEmpty && parts.isEmpty then none
    else if token t = ascii "use" ∧ t.length > 3 then do
      let (name, rest) ← readName (t.drop 3 ++ [59]) 59
      if parts.isEmpty || !rest.isEmpty then none else
      let (ns, script) ← readUses parts
      some (name :: ns, script)
    else some ([], [59].intercalate (t :: parts))

/-- A term may start with a left parenthesis touching the tag. Other tags
require a whole whitespace-delimited word. -/
def tag (xs : Cells) : Option (Nat × Cells) :=
  let w := strip xs
  if w.take 4 = ascii "term" ∧ ((w.drop 4).headD 32 ≤ 32 ∨ (w.drop 4).headD 32 = 40) then
    some (3, w.drop 4)
  else if token w = ascii "affine" then some (5, w.drop 6)
  else if token w = ascii "logic" then some (4, w.drop 5)
  else none

def marker (seen : Cells) : Cells → Option (Nat × Cells)
  | 98 :: 121 :: sep :: tail =>
    if sep ≤ 32 ∧ (seen.headD 127 ≤ 32 ∨ seen.headD 127 = 41) then tag tail else none
  | _ => none

/-- Leftmost recognized rule. A bare proposition named by does not end its
own statement. The returned suffix still includes the rule marker. -/
def findRule (seen : Cells) : Cells → Option (Cells × Cells)
  | [] => none
  | c :: cs => if (marker seen (c :: cs)).isSome then some (seen,c :: cs)
    else findRule (c :: seen) cs

theorem findRule_span {seen xs front back} (ok : findRule seen xs = some (front,back)) :
    seen.reverse ++ xs = front.reverse ++ back ∧ (marker front back).isSome := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons c cs ih =>
    rw [findRule] at ok
    split at ok
    · cases ok; exact ⟨rfl,by assumption⟩
    · simpa using ih ok

def classify (xs : Cells) : Option Rule := do
  let (rev, suffix) ← findRule [] (strip xs)
  let (kind, args) ← marker rev suffix
  match kind with
  | 3 => some .term
  | 5 => if args.isEmpty then some .affine else none
  | 4 =>
    let goal := (strip rev).reverse
    let (uses,script) ← readUses (args.splitOn 59)
    if goal.isEmpty then none else some (.logic ⟨goal, uses, script⟩)
  | _ => none

def read (line : Cells) : Option Decl := do
  if !declaration line then none else
  let (name, body) ← readName (line.dropWhile (!space ·)) 58
  let kind := if token line = ascii "def" then some Rule.term else classify body
  let rule ← kind
  some ⟨name,line,rule⟩

theorem read_exact {line d} (ok : read line = some d) :
    declaration line = true ∧ d.line = line ∧ d.name ≠ [] ∧
    ∃ body, readName (line.dropWhile (!space ·)) 58 = some (d.name,body) ∧
      (if token line = ascii "def" then some Rule.term else classify body) = some d.rule := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i head
  obtain ⟨⟨name,body⟩,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rule, eq, e⟩ := Option.bind_eq_some_iff.mp ok
  cases e
  exact ⟨by simpa using head, rfl, (name_span parsed).1, body, parsed, eq⟩

/-- Which commands were consumed as dependencies, in source order.
There must be a nonempty remaining proof. -/
inductive Uses : List Cells → List Cells → Cells → Prop where
  | done {part parts} : ¬((strip part).isEmpty && parts.isEmpty) = true →
      ¬(token (strip part) = ascii "use" ∧ (strip part).length > 3) →
      Uses (part :: parts) [] ([59].intercalate (strip part :: parts))
  | next {part parts n ns proof} :
      token (strip part) = ascii "use" → (strip part).length > 3 →
      readName ((strip part).drop 3 ++ [59]) 59 = some (n,[]) →
      Uses parts ns proof → Uses (part :: parts) (n :: ns) proof

theorem uses_iff {parts names proof} :
    readUses parts = some (names,proof) ↔ Uses parts names proof := by
  constructor
  · induction parts generalizing names with
    | nil => simp [readUses]
    | cons part parts ih =>
      intro ok
      rw [readUses] at ok
      dsimp only at ok
      split at ok <;> try contradiction
      rename_i h
      split at ok
      · rename_i good
        obtain ⟨⟨name,rest⟩,eq,ok⟩ := Option.bind_eq_some_iff.mp ok
        dsimp only at ok
        split at ok <;> try contradiction
        rename_i valid
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', not_or,
          Bool.not_eq_false] at valid
        obtain ⟨⟨ns,script⟩,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
        cases ok
        exact .next good.1 good.2 (by simpa [valid.2] using eq) (ih tail)
      · cases ok; exact .done h (by assumption)
  · intro g
    induction g with
    | done h k => rw [readUses]; dsimp only; rw [ite_eq_right h, ite_eq_right k]
    | @next part parts n ns proof key len found tail ih =>
      have ne : parts ≠ [] := by cases tail <;> simp
      simp [readUses,key,len,found,ih,ne]

/-- A dependency cannot swallow a missing proof or extend past the last
semicolon. This also bounds the number of repeated uses. -/
theorem Uses.shorter {parts names proof} (h : Uses parts names proof) :
    names.length < parts.length := by
  induction h with
  | done => simp
  | next _ _ _ _ ih => exact Nat.succ_lt_succ ih

end FormLang.Stage2.ProofSource
