import FormLang.Stage2.LogicSourceLex
import FormLang.Stage2.LogicLedger

/-!
Precedence and binding in the `read_formula` pass of `bootstrap/logic_source.form`.
The index of `Term` tracks the sole active binder. In particular a predicate
occurrence produces the ledger language's bound placeholder only after an
exact spelling check. A ledger path can also occur underneath a binder.
-/
namespace FormLang.Stage2.LogicSource
open LogicLedger

/-- One or more comma-separated names, including the closing `]`. -/
inductive Names : Tokens → List Bytes → Tokens → Prop where
  | last {w rest} : Names (.name w :: .closeList :: rest) [w] rest
  | more {w ts ws rest} : Names ts ws rest → Names (.name w :: .comma :: ts) (w :: ws) rest

inductive Path : Tokens → List Bytes → Tokens → Prop where
  | empty {rest} : Path (.closeList :: rest) [] rest
  | names {ts ws rest} : Names ts ws rest → Path ts ws rest

private def readNames : Tokens → Option (List Bytes × Tokens)
  | .name w :: .closeList :: rest => some ([w], rest)
  | .name w :: .comma :: ts => (readNames ts).map fun (ws, rest) => (w :: ws, rest)
  | _ => none

private def readPath : Tokens → Option (List Bytes × Tokens)
  | .closeList :: rest => some ([], rest)
  | ts => readNames ts

inductive Scope where
  | outer
  | bound (index : Bytes)

def Scope.arg : Scope → Type
  | .outer => Binder
  | .bound _ => Nat

abbrev Term (s : Scope) := Expr s.arg

inductive Prec where
  | primary | tight | loose

/-- A typed prefix grammar. The first index is the remaining depth including
this position. The guest stack grows from 6000 by 2 per recursive call and
allows the current position at 6256, so the initial allowance is 129.
Both connectives associate to the right. Only a pending `&` refuses `->`.
The negative lookaheads rule out a shorter parse of the same token prefix. -/
inductive Formula : Nat → (s : Scope) → Prec → Tokens → Term s → Tokens → Prop where
  | atom {n s p rest} : p ≠ ascii "forall" → rest.head? ≠ some .openList →
      Formula (n+1) s .primary (.name p :: rest) (.name (ident p)) rest
  | pred {n i p rest} : p ≠ ascii "forall" → p ≠ ascii "Holds" →
      Formula (n+1) (.bound i) .primary
        (.name p :: .openList :: .name i :: .closeList :: rest) (.extra (ident p)) rest
  | holds {n s ts ws rest} : Path ts ws rest →
      Formula (n+1) s .primary (.name (ascii "Holds") :: .openList :: ts)
        (.ledger (ws.map ident)) rest
  | parens {n s ts x rest} : Formula n s .loose ts x (.right :: rest) →
      Formula (n+1) s .primary (.left :: ts) x rest
  | all {n i ts b rest} : Formula n (.bound i) .loose ts b rest →
      Formula (n+1) .outer .primary (.name (ascii "forall") :: .name i :: .dot :: ts)
        (.extra b) rest
  | single {n s ts x rest} : Formula (n+1) s .primary ts x rest → rest.head? ≠ some .amp →
      Formula (n+1) s .tight ts x rest
  | conj {n s ts x more y rest} : Formula (n+1) s .primary ts x (.amp :: more) →
      Formula n s .tight more y rest → Formula (n+1) s .tight ts (.conj x y) rest
  | stop {n s ts x rest} : Formula (n+1) s .tight ts x rest → rest.head? ≠ some .arrow →
      Formula (n+1) s .loose ts x rest
  | imp {n s ts x more y rest} : Formula (n+1) s .tight ts x (.arrow :: more) →
      Formula n s .loose more y rest → Formula (n+1) s .loose ts (.imp x y) rest

private abbrev Result (s : Scope) := Option (Term s × Tokens)
private abbrev Reader := (s : Scope) → Prec → Tokens → Result s

private def readAll (sub : Reader) : (s : Scope) → Tokens → Result s
  | .outer, .name i :: .dot :: ts => (sub (.bound i) .loose ts).map fun (b, rest) => (.extra b, rest)
  | _, _ => none

private def readPred (p : Bytes) : (s : Scope) → Tokens → Result s
  | .bound i, .name j :: .closeList :: rest =>
    if i = j then some (.extra (ident p), rest) else none
  | _, _ => none

private def primary (sub : Reader) (s : Scope) : Tokens → Result s
  | .left :: ts => do
    let (x, .right :: rest) ← sub s .loose ts | none
    return (x, rest)
  | .name p :: ts =>
    if p = ascii "forall" then readAll sub s ts
    else match ts with
    | .openList :: more =>
      if p = ascii "Holds" then (readPath more).map fun (ws, rest) => (.ledger (ws.map ident), rest)
      else readPred p s more
    | _ => some (.name (ident p), ts)
  | _ => none

private def tight (sub : Reader) (s : Scope) (ts : Tokens) : Result s := do
  let (x, rest) ← primary sub s ts
  match rest with
  | .amp :: more => (sub s .tight more).map fun (y, after) => (.conj x y, after)
  | _ => return (x, rest)

private def loose (sub : Reader) (s : Scope) (ts : Tokens) : Result s := do
  let (x, rest) ← tight sub s ts
  match rest with
  | .arrow :: more => (sub s .loose more).map fun (y, after) => (.imp x y, after)
  | _ => return (x, rest)

private def readFormula : Nat → Reader
  | 0, _, _, _ => none
  | n+1, s, .primary, ts => primary (readFormula n) s ts
  | n+1, s, .tight, ts => tight (readFormula n) s ts
  | n+1, s, .loose, ts => loose (readFormula n) s ts

def statement (ts : Tokens) : Option Statement := do
  let (x, []) ← readFormula 129 .outer .loose ts | none
  return x

private theorem readNames_sound {ts ws rest} (ok : readNames ts = some (ws, rest)) :
    Names ts ws rest := by
  induction ts using readNames.induct generalizing ws with
  | case1 => cases ok; exact .last
  | case2 w ts ih =>
    rw [readNames] at ok
    obtain ⟨⟨xs, after⟩, found, eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact .more (ih found)
  | case3 => rw [readNames] at ok <;> first | contradiction | assumption

private theorem Names.complete {ts ws rest} (h : Names ts ws rest) :
    readNames ts = some (ws, rest) := by
  induction h with
  | last => rfl
  | more _ ih => rw [readNames, ih]; rfl

private theorem readPath_iff {ts ws rest} : readPath ts = some (ws, rest) ↔ Path ts ws rest := by
  constructor
  · intro ok
    unfold readPath at ok
    split at ok
    · cases ok; exact .empty
    · exact .names (readNames_sound ok)
  · intro h
    cases h with
    | empty => rfl
    | names h => have ok := h.complete; cases h <;> exact ok

private theorem Formula.complete {n s p ts x rest} (h : Formula n s p ts x rest) :
    readFormula n s p ts = some (x, rest) := by
  induction h with
  | atom nf no =>
    rw [readFormula, primary, ite_eq_right nf]
    exact fun _ eq => no (List.head?_eq_some_iff.mpr ⟨_, eq⟩)
  | pred nf nh => rw [readFormula, primary, ite_eq_right nf]; simp [nh, readPred]
  | holds path =>
    rw [readFormula, primary, ite_eq_right (by decide)]
    rw [ite_eq_left rfl, readPath_iff.mpr path]; rfl
  | parens _ ih => rw [readFormula, primary, ih]; rfl
  | all _ ih => rw [readFormula, primary, ite_eq_left rfl, readAll, ih] <;> simp
  | single _ no ih =>
    simp only [readFormula] at ih ⊢
    simp only [tight, ih, Bind.bind, Option.bind]
    split
    · exact absurd rfl no
    · rfl
  | conj _ _ lhs rhs =>
    simp only [readFormula] at lhs ⊢
    simp only [tight, lhs, Bind.bind, Option.bind, rhs, Option.map_some]
  | stop _ no ih =>
    simp only [readFormula] at ih ⊢
    simp only [loose, ih, Bind.bind, Option.bind]
    split
    · exact absurd rfl no
    · rfl
  | imp _ _ lhs rhs =>
    simp only [readFormula] at lhs ⊢
    simp only [loose, lhs, Bind.bind, Option.bind, rhs, Option.map_some]

private def Sound (sub : Reader) (n : Nat) : Prop :=
  ∀ {s p ts x rest}, sub s p ts = some (x, rest) → Formula n s p ts x rest

private theorem primary_sound {sub n} (sound : Sound sub n) {s ts x rest}
    (ok : primary sub s ts = some (x, rest)) : Formula (n+1) s .primary ts x rest := by
  unfold primary at ok
  split at ok
  · obtain ⟨⟨a, after⟩, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases after with
    | nil => contradiction
    | cons t tail =>
      cases t <;> try contradiction
      cases eq
      exact .parens (sound found)
  · rename_i p ts
    split at ok
    · subst p
      unfold readAll at ok
      split at ok <;> try contradiction
      obtain ⟨⟨b, after⟩, found, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact .all (sound found)
    · rename_i nf
      split at ok
      · split at ok
        · subst p
          obtain ⟨⟨ws, after⟩, found, eq⟩ := Option.map_eq_some_iff.mp ok
          cases eq
          exact .holds (readPath_iff.mp found)
        · rename_i nh
          unfold readPred at ok
          split at ok <;> try contradiction
          split at ok <;> try contradiction
          rename_i eq
          cases eq
          cases ok
          exact .pred nf nh
      · rename_i ts no
        cases ok
        exact .atom nf (by simpa only [Ne, List.head?_eq_some_iff, not_exists] using no)
  · contradiction

private theorem tight_sound {sub n} (sound : Sound sub n) {s ts x rest}
    (ok : tight sub s ts = some (x, rest)) : Formula (n+1) s .tight ts x rest := by
  obtain ⟨⟨a, after⟩, found, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · obtain ⟨⟨b, tail⟩, rhs, eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact .conj (primary_sound sound found) (sound rhs)
  · rename_i no
    cases eq
    exact .single (primary_sound sound found) (by simpa only [Ne, List.head?_eq_some_iff, not_exists] using no)

private theorem loose_sound {sub n} (sound : Sound sub n) {s ts x rest}
    (ok : loose sub s ts = some (x, rest)) : Formula (n+1) s .loose ts x rest := by
  obtain ⟨⟨a, after⟩, found, eq⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at eq
  split at eq
  · obtain ⟨⟨b, tail⟩, rhs, eq⟩ := Option.map_eq_some_iff.mp eq
    cases eq
    exact .imp (tight_sound sound found) (sound rhs)
  · rename_i no
    cases eq
    exact .stop (tight_sound sound found) (by simpa only [Ne, List.head?_eq_some_iff, not_exists] using no)

private theorem formula_sound (n : Nat) : Sound (readFormula n) n := by
  induction n with
  | zero => intro s p ts x rest ok; cases ok
  | succ n ih =>
    intro s p ts x rest ok
    cases p with
    | primary => exact primary_sound ih ok
    | tight => exact tight_sound ih ok
    | loose => exact loose_sound ih ok

theorem statement_iff {ts x} : statement ts = some x ↔ Formula 129 .outer .loose ts x [] := by
  constructor
  · intro ok
    obtain ⟨⟨a, after⟩, found, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases after <;> cases eq
    exact formula_sound 129 found
  · intro h
    rw [statement, h.complete]
    rfl

end FormLang.Stage2.LogicSource
