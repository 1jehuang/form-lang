import FormLang.Stage2.LogicSourceStatement

/-!
Relate the public `LogicLedger.admissible` check to *all* paths in a parsed
statement, including paths in binder bodies. Separately recover the source
spellings of each atom, ledger component and predicate in the resulting AST.
-/
namespace FormLang.Stage2.LogicSource
open LogicLedger

private def collect {α β : Type} (atom : Nat → List β) (path : List Nat → List β)
    (more : α → List β) : Expr α → List β
  | .name p => atom p
  | .ledger xs => path xs
  | .extra a => more a
  | .conj a b | .imp a b => collect atom path more a ++ collect atom path more b

private def bodyPaths : Binder → List (List Nat) :=
  collect (fun _ => []) (fun xs => [xs]) (fun _ => [])

/-- One entry per `Holds[...]`, preserving empty lists and repetitions. -/
def paths : Statement → List (List Nat) := collect (fun _ => []) (fun xs => [xs]) bodyPaths

/- The check alone does not distinguish absence from a forbidden occurrence.
Conjoining a witness known to be legal isolates the second bit. This gives a
compositional argument without referring to any private interner key. -/
private def both (x : Nat) (s : Statement) : Bool × Bool :=
  (admissible x s, admissible x (.conj s (.ledger [x])))

private def combine (p q : Bool × Bool) : Bool × Bool :=
  ((p.1 || q.1) && p.2 && q.2, p.2 && q.2)

private def tests {α} (p q : α → Bool) (a witness : List α) : Bool × Bool :=
  (a.any p && a.all q, (a ++ witness).any p && (a ++ witness).all q)

private theorem tests_append {α} (p q : α → Bool) (a b witness : List α)
    (seen : witness.any p = true) (legal : witness.all q = true) :
    tests p q (a ++ b) witness = combine (tests p q a witness) (tests p q b witness) := by
  simp [tests, combine, List.any_append, List.all_append, seen, legal]
  cases a.any p <;> cases a.all q <;> cases b.any p <;> cases b.all q <;> rfl

private theorem both_conj (x : Nat) (a b : Statement) :
    both x (.conj a b) = combine (both x a) (both x b) := by
  unfold both admissible
  apply tests_append
  · change (decide (x ∈ [x]) || false) = true
    simp
  · rfl

private def checks (x : Nat) (ps : List (List Nat)) :=
  tests (fun ys => decide (x ∈ ys)) (fun ys => decide (x ∉ ys.tail)) ps [[x]]

private theorem checks_append (x : Nat) (as bs : List (List Nat)) :
    checks x (as ++ bs) = combine (checks x as) (checks x bs) :=
  tests_append _ _ _ _ _ (by simp) (by simp)

private theorem combine_checks {x : Nat} {a b : Statement} {as bs : List (List Nat)}
    (ha : both x a = checks x as) (hb : both x b = checks x bs) :
    both x (.conj a b) = checks x (as ++ bs) := by
  rw [both_conj, ha, hb, checks_append]

private theorem both_body (x : Nat) (b : Binder) : both x (.extra b) = checks x (bodyPaths b) := by
  induction b with
  | conj _ _ ha hb | imp _ _ ha hb => exact combine_checks ha hb
  | _ => rfl

private theorem both_paths (x : Nat) (s : Statement) : both x s = checks x (paths s) := by
  induction s with
  | conj _ _ ha hb | imp _ _ ha hb => exact combine_checks ha hb
  | extra b => exact both_body x b
  | _ => rfl

/-- A ledger must actually mention `x`. No path may mention it beyond the
first position, even if that path also starts with `x`. -/
theorem admissible_iff {x : Nat} {s : Statement} : admissible x s = true ↔
    (∃ ys ∈ paths s, x ∈ ys) ∧ (∀ ys ∈ paths s, x ∉ ys.tail) := by
  have eq := congrArg Prod.fst (both_paths x s)
  simp only [both, checks, tests] at eq
  rw [eq]
  simp [List.any_eq_true, List.all_eq_true]

private def extraIds : (s : Scope) → s.arg → List Nat
  | .outer => collect (fun p => [p]) id (fun p => [p])
  | .bound _ => fun p => [p]

/-- Atom, ledger and predicate IDs in occurrence order. The bound index is
not a free name in the ledger AST. -/
def ids {s : Scope} : Term s → List Nat := collect (fun p => [p]) id (extraIds s)

private theorem collect_mem {α : Type} {xs : List Nat} {k : Nat} (hk : k ∈ xs)
    (ps : α → List (List Nat)) (ns : α → List Nat) (extra : ∀ a, xs ∈ ps a → k ∈ ns a)
    (e : Expr α) (mem : xs ∈ collect (fun _ => []) (fun ys => [ys]) ps e) :
    k ∈ collect (fun p => [p]) id ns e := by
  induction e with
  | name => contradiction
  | ledger => cases List.mem_singleton.mp mem; exact hk
  | extra a => exact extra a mem
  | conj _ _ ha hb | imp _ _ ha hb =>
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp ha hb)

theorem path_ids {s : Statement} {xs k} (path : xs ∈ paths s) (mem : k ∈ xs) :
    k ∈ ids (s := .outer) s :=
  collect_mem mem bodyPaths (extraIds .outer)
    (fun b => collect_mem mem (fun _ => []) (fun p => [p]) (by simp) b) s path

private theorem Names.mem {ts ws rest} (h : Names ts ws rest) {t : Token}
    (mem : t ∈ ws.map Token.name ∨ t ∈ rest) : t ∈ ts := by
  induction h with
  | last =>
    simp at mem ⊢
    exact mem.imp_right Or.inr
  | more _ ih =>
    rw [List.map_cons, List.mem_cons, or_assoc] at mem
    rcases mem with rfl | later
    · exact .head _
    · exact .tail _ (.tail _ (ih later))

private theorem Path.mem {ts ws rest} (h : Path ts ws rest) {t : Token}
    (mem : t ∈ ws.map Token.name ∨ t ∈ rest) : t ∈ ts := by
  cases h with
  | empty => exact .tail _ (mem.resolve_left (by simp))
  | names h => exact h.mem mem

private theorem Formula.remaining {n s p ts x rest} (h : Formula n s p ts x rest) {t : Token}
    (mem : t ∈ rest) : t ∈ ts := by
  induction h with
  | atom => exact .tail _ mem
  | pred => exact .tail _ (.tail _ (.tail _ (.tail _ mem)))
  | holds path => exact .tail _ (.tail _ (path.mem (.inr mem)))
  | parens _ ih => exact .tail _ (ih (.tail _ mem))
  | all _ ih => exact .tail _ (.tail _ (.tail _ (ih mem)))
  | single _ _ ih | stop _ _ ih => exact ih mem
  | conj _ _ lhs rhs | imp _ _ lhs rhs => exact lhs (.tail _ (rhs mem))

theorem Formula.references {n s p ts x rest k} (h : Formula n s p ts x rest) (mem : k ∈ ids x) :
    ∃ w, .name w ∈ ts ∧ k = ident w := by
  induction h with
  | atom | pred => exact ⟨_, .head _, List.mem_singleton.mp mem⟩
  | holds path =>
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    exact ⟨w, .tail _ (.tail _ (path.mem (.inl (List.mem_map_of_mem hw)))), rfl⟩
  | parens _ ih =>
    obtain ⟨w, hw, eq⟩ := ih mem
    exact ⟨w, .tail _ hw, eq⟩
  | all _ ih =>
    obtain ⟨w, hw, eq⟩ := ih mem
    exact ⟨w, .tail _ (.tail _ (.tail _ hw)), eq⟩
  | single _ _ ih | stop _ _ ih => exact ih mem
  | conj left _ lhs rhs | imp left _ lhs rhs =>
    rcases List.mem_append.mp mem with first | later
    · exact lhs first
    · obtain ⟨w, hw, eq⟩ := rhs later
      exact ⟨w, left.remaining (.tail _ hw), eq⟩

/-- The ID comes from a full identifier token in `cs`. -/
def Spelling (cs : Bytes) (k : Nat) : Prop :=
  ∃ ts w, Lex cs ts ∧ .name w ∈ ts ∧ k = ident w

theorem Lex.origin {cs ts w} (h : Lex cs ts) (mem : .name w ∈ ts) : Spelling cs (ident w) :=
  ⟨ts, w, h, mem, rfl⟩

theorem Spelling.bytes {cs k} (h : Spelling cs k) :
    ∃ w, Identifier w ∧ k = ident w ∧ ∃ pre rest, cs = pre ++ w ++ rest ∧ Run letter w.tail rest := by
  obtain ⟨_, w, lexed, mem, rfl⟩ := h
  exact ⟨w, (lexed.spelling mem).1, rfl, (lexed.spelling mem).2⟩

theorem Formula.spelling {cs n s p ts x rest k} (h : Formula n s p ts x rest) (lexed : Lex cs ts)
    (mem : k ∈ ids x) : Spelling cs k := by
  obtain ⟨w, hw, rfl⟩ := h.references mem
  exact lexed.origin hw

end FormLang.Stage2.LogicSource
