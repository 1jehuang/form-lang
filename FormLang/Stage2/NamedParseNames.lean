import FormLang.Stage2.NamedParseLex

/-!
# `register_list`, `scalar_only` and the name field

Use first-match resolution on full byte strings. `field_extend` gives the
observable update of `[name + 3]`: a fresh terminal gets `count + 1` and
all other spellings keep their old tag. This abstracts the guest's actual
sibling links, allocation and word memory, not the declaration order.
-/
namespace FormLang.Stage2.NamedParse

abbrev Names := List Bytes

/-- The physical index is zero-based, but zero in the field means missing. -/
def resolve (ns : Names) (x : Bytes) : Option (Fin ns.length) :=
  if h : ns.idxOf x < ns.length then some ⟨ns.idxOf x, h⟩ else none

def field (ns : Names) (x : Bytes) : Nat :=
  ((resolve ns x).map (fun i => i.val + 1)).getD 0

theorem resolve_none (ns : Names) (x : Bytes) : resolve ns x = none ↔ x ∉ ns := by
  unfold resolve
  split
  · rename_i h; simp [List.idxOf_lt_length_iff.mp h]
  · rename_i h; simp [mt List.idxOf_lt_length_iff.mpr h]

theorem resolve_iff {ns : Names} (distinct : ns.Nodup) (x : Bytes) (i : Fin ns.length) :
    resolve ns x = some i ↔ x = ns.get i := by
  constructor
  · unfold resolve; split
    · rename_i h
      rintro eq
      cases Option.some.inj eq
      exact (List.getElem_idxOf h).symm
    · simp
  · rintro rfl
    unfold resolve
    have h : ns.idxOf (ns.get i) = i.val := distinct.idxOf_getElem _ i.isLt
    rw [dite_eq_left (show ns.idxOf (ns.get i) < ns.length by omega)]
    exact congrArg some (Fin.ext h)

private theorem field_eq (ns : Names) (x : Bytes) :
    field ns x = if x ∈ ns then ns.idxOf x + 1 else 0 := by
  unfold field resolve
  split
  · rename_i h; simp [List.idxOf_lt_length_iff.mp h]
  · rename_i h; simp [mt List.idxOf_lt_length_iff.mpr h]

theorem field_zero (ns : Names) (x : Bytes) : field ns x = 0 ↔ x ∉ ns := by
  simp [field_eq]

theorem field_extend {ns : Names} {x : Bytes} (fresh : x ∉ ns) (y : Bytes) :
    field (ns ++ [x]) y = if y = x then ns.length + 1 else field ns y := by
  by_cases h : y = x
  · subst y; simp [field_eq, List.idxOf_append, fresh]
  · simp [field_eq, List.idxOf_append, h]; split <;> simp_all

def Table (ns : Names) : Prop :=
  ns.Nodup ∧ ns.length ≤ 26 ∧ ∀ x ∈ ns, Register x

def Declared (ns : Names) : Prop := ns ≠ [] ∧ Table ns

theorem field_home {ns : Names} (ok : Table ns) (i : Fin ns.length) :
    field ns (ns.get i) = i.val + 1 ∧ i.val + 1 ≤ 26 := by
  have lookup := (resolve_iff ok.1 _ i).mpr rfl
  exact ⟨by rw [field, lookup]; rfl, Nat.le_trans i.isLt ok.2.1⟩

private theorem snoc (ns : Names) (x : Bytes) :
    Table (ns ++ [x]) ↔ Table ns ∧ Register x ∧ field ns x = 0 ∧ ns.length < 26 := by
  simp only [Table, List.nodup_append, List.forall_mem_append,
    List.forall_mem_singleton, List.length_append, List.length_singleton, field_zero]
  constructor
  · rintro ⟨⟨distinct, _, fresh⟩, len, names, name⟩
    exact ⟨⟨distinct, by omega, names⟩, name, fun h => fresh x h rfl, len⟩
  · rintro ⟨⟨distinct, _, names⟩, name, fresh, len⟩
    exact ⟨⟨distinct, by simp, fun a h eq => fresh (eq ▸ h)⟩, len, names, name⟩

/-- Fold the real local checks left to right. This is the scalar-only
path, which rejects an empty declaration after reaching the first LF. -/
def declare (ns : Names) : Names → Bool
  | [] => !ns.isEmpty
  | x :: xs => register x && field ns x == 0 && ns.length < 26 && declare (ns ++ [x]) xs

private theorem declare_aux (ns xs : Names) :
    Table ns ∧ declare ns xs = true ↔ Declared (ns ++ xs) := by
  induction xs generalizing ns with
  | nil => simp [declare, Declared, and_comm]
  | cons x xs ih =>
    rw [← List.singleton_append (x := x) (l := xs), ← List.append_assoc, ← ih, snoc]
    simp [declare, register_iff, and_assoc]

theorem declare_iff (ns : Names) : declare [] ns = true ↔ Declared ns := by
  have empty : Table [] := by simp [Table]
  simpa only [empty, true_and, List.nil_append] using declare_aux [] ns

/-- Lift a token inverse to a whole list, without dropping malformed entries. -/
theorem readList_iff {α β : Type} {read : α → Option β} {emit : β → α}
    (spec : ∀ x y, read x = some y ↔ x = emit y) (xs : List α) (ys : List β) :
    xs.mapM read = some ys ↔ xs = ys.map emit := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases ys <;> simp [bind, pure, Option.bind_eq_some_iff, spec, ih]

private def asName : Token → Option Bytes
  | .name x => some x
  | _ => none

def header (ns : Names) : Row := .name registers :: ns.map Token.name

def readHeader : Row → Option Names
  | .name k :: ts => if k = registers then (ts.mapM asName).filter (declare []) else none
  | _ => none

theorem readHeader_iff (ts : Row) (ns : Names) :
    readHeader ts = some ns ↔ ts = header ns ∧ Declared ns := by
  have spec (t : Token) (x : Bytes) : asName t = some x ↔ t = .name x := by
    cases t <;> simp [asName]
  cases ts with
  | nil => simp [readHeader, header]
  | cons t ts =>
    cases t <;> simp [readHeader, header, Option.filter_eq_some_iff, readList_iff spec,
      declare_iff, and_assoc]

theorem readHeader_reject (ns : Names) : readHeader (header ns) = none ↔ ¬Declared ns := by
  have read : ((ns.map Token.name).mapM asName) = some ns :=
    (readList_iff (read := asName) (emit := Token.name)
      (by intro t x; cases t <;> simp [asName]) _ _).mpr rfl
  simp [header, readHeader, read, Option.filter, declare_iff]

end FormLang.Stage2.NamedParse
