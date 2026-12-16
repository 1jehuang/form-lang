import FormLang.Stage2.NamedParseNames

/-!
# `register_list` followed by `vector_list` in `bootstrap/registers.form`

On this path the scalar list can be empty. The vector bank is separate,
but its names share the register field of each full-spelling trie entry.
Labels use a different field. This is an algorithm model, not a proof of
trie allocation or of the machine execution of the assembler.
-/
namespace FormLang.Stage2.NamedVector
open NamedParse

/-- The shared `[name + 3]` field. Zero is neither scalar nor vector. -/
def tag (ns vs : Names) (x : Bytes) : Nat :=
  if field vs x = 0 then field ns x else 32 + field vs x

variable {ns vs : Names} {x : Bytes}

theorem tag_zero : tag ns vs x = 0 ↔ x ∉ ns ∧ x ∉ vs := by
  by_cases h : x ∈ vs <;> simp [tag, field_zero, h]

/-- Incremental installation does not change any other terminal, even
when one spelling is a proper prefix of the other. -/
theorem tag_extend (fresh : tag ns vs x = 0) (y : Bytes) :
    tag ns (vs ++ [x]) y = if y = x then 33 + vs.length else tag ns vs y := by
  rw [tag, field_extend (tag_zero.mp fresh).2]
  by_cases same : y = x
  · rw [ite_eq_left same, ite_eq_left same]; split <;> omega
  · rw [ite_eq_right same, ite_eq_right same]; rfl

def Bank (ns vs : Names) : Prop :=
  vs.Nodup ∧ vs.length ≤ 16 ∧ ∀ x ∈ vs, Register x ∧ x ∉ ns

structure Declared (ns vs : Names) : Prop where
  scalars : Table ns
  nonempty : vs ≠ []
  bank : Bank ns vs

theorem Declared.separate (ok : Declared ns vs) (i : Fin vs.length) : vs.get i ∉ ns :=
  (ok.bank.2.2 _ (List.get_mem _ _)).2

theorem Declared.scalar (ok : Declared ns vs) (i : Fin ns.length) :
    tag ns vs (ns.get i) = i.val + 1 ∧ i.val + 1 ≤ 26 := by
  have miss : ns.get i ∉ vs := fun h => (ok.bank.2.2 _ h).2 (List.get_mem _ _)
  rw [tag, ite_eq_left ((field_zero _ _).mpr miss)]
  exact field_home ok.scalars i

theorem Declared.vector (ok : Declared ns vs) (i : Fin vs.length) :
    tag ns vs (vs.get i) = 33 + i.val ∧ 33 + i.val ≤ 48 := by
  have hit := (resolve_iff ok.bank.1 _ i).mpr rfl
  have := ok.bank.2.1
  rw [tag, field, hit]; simp only [Option.map_some, Option.getD_some]; split <;> omega

/-- Recover the exact declaration index, not just the class of the name. -/
theorem Declared.lookup (ok : Declared ns vs) (x : Bytes) :
    33 ≤ tag ns vs x ↔ ∃ i, resolve vs x = some i ∧ tag ns vs x - 33 = i.val := by
  cases h : resolve vs x with
  | some i =>
    have eq := (resolve_iff ok.bank.1 _ _).mp h
    have hi := (ok.vector i).1
    rw [eq, hi]; simp
  | none =>
    have miss := (resolve_none _ _).mp h
    rw [tag, ite_eq_left ((field_zero _ _).mpr miss)]
    cases hs : resolve ns x with
    | none => rw [field, hs]; simp
    | some i =>
      have := ok.scalars.2.1
      rw [field, hs]; simp; omega

private theorem snoc (ns vs : Names) (x : Bytes) :
    Bank ns (vs ++ [x]) ↔ Bank ns vs ∧ Register x ∧ tag ns vs x = 0 ∧ vs.length < 16 := by
  simp only [Bank, List.nodup_append, List.forall_mem_append, List.forall_mem_singleton,
    List.length_append, List.length_singleton, tag_zero]
  constructor
  · rintro ⟨⟨nd, _, fresh⟩, size, all, name, scalar⟩
    exact ⟨⟨nd, by omega, all⟩, name, ⟨scalar, fun h => fresh x h rfl⟩, size⟩
  · rintro ⟨⟨nd, _, all⟩, name, ⟨scalar, fresh⟩, size⟩
    exact ⟨⟨nd, by simp, fun a h eq => fresh (eq ▸ h)⟩, size, all, name, scalar⟩

/-- The guest checks freshness and capacity before each write, then
rejects `target == 0` at the end of the list. -/
def declare (ns vs : Names) : Names → Bool
  | [] => !vs.isEmpty
  | x :: xs => register x && tag ns vs x == 0 && vs.length < 16 && declare ns (vs ++ [x]) xs

private theorem declare_aux (ns vs xs : Names) :
    Bank ns vs ∧ declare ns vs xs = true ↔ Bank ns (vs ++ xs) ∧ vs ++ xs ≠ [] := by
  induction xs generalizing vs with
  | nil => simp [declare]
  | cons x xs ih =>
    rw [← List.singleton_append (x := x) (l := xs), ← List.append_assoc, ← ih, snoc]
    simp [declare, register_iff, and_assoc]

theorem declare_iff (ns vs : Names) : declare ns [] vs = true ↔ Bank ns vs ∧ vs ≠ [] := by
  have empty : Bank ns [] := by simp [Bank]
  simpa only [empty, true_and, List.nil_append] using declare_aux ns [] vs

def readRegisters (ts : Row) : Option Names :=
  if ts = header [] then some [] else readHeader ts

theorem readRegisters_iff (ts : Row) (ns : Names) :
    readRegisters ts = some ns ↔ ts = header ns ∧ Table ns := by
  cases ns with
  | nil => simp [readRegisters, readHeader_iff, NamedParse.Declared, Table]
  | cons x xs =>
    by_cases h : ts = header []
    · simp [readRegisters, h, header]
    · simp [readRegisters, h, readHeader_iff, NamedParse.Declared]

/-- `vectors:` and `vectors = ...` are not declarations. The scalar
frontend handles those files. An empty `vectors` declaration is invalid. -/
def vectorHeader (vs : Names) : Row := .name vectors :: vs.map Token.name

private def asName : Token → Option Bytes
  | .name x => some x
  | _ => none

def readVectors (ns : Names) : Row → Option Names
  | .name k :: ts => if k = vectors then (ts.mapM asName).filter (declare ns []) else none
  | _ => none

theorem readVectors_iff (ns : Names) (ts : Row) (vs : Names) :
    readVectors ns ts = some vs ↔ ts = vectorHeader vs ∧ Bank ns vs ∧ vs ≠ [] := by
  have spec (t : Token) (x : Bytes) : asName t = some x ↔ t = .name x := by
    cases t <;> simp [asName]
  cases ts with
  | nil => simp [readVectors, vectorHeader]
  | cons t ts =>
    cases t <;> simp [readVectors, vectorHeader, Option.filter_eq_some_iff, readList_iff spec,
      declare_iff, and_assoc]

theorem contextual (ns : Names) (ts : Row) :
    readVectors ns (.name vectors :: .sym 61 :: ts) = none ∧
    readVectors ns (.name vectors :: .sym 58 :: ts) = none := by
  simp [readVectors, List.mapM_cons, asName]

end FormLang.Stage2.NamedVector
