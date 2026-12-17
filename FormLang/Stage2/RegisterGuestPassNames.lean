import FormLang.Stage2.RegisterGuestPassSymbols

/-!
# A common induction for the two declaration lists

When `vec` is true, `base` is the fixed scalar bank and `xs` the growing
vector bank. Otherwise `xs` is the growing scalar bank. No list tested at
this point has to be nonempty: the guest checks that after the final LF.
-/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Bytes Names Register Token)
open NamedControl (MarkedRow erase)

def scalars (vec : Bool) (base xs : Names) : Names := if vec then base else xs

def groups (vec : Bool) (xs : Names) : Names := if vec then xs else []

def cap (vec : Bool) : Fin (2^64) := if vec then 16 else 26

def value (vec : Bool) (k : Nat) : Nat := if vec then 33 + k else k + 1

def Valid (vec : Bool) (base xs : Names) : Prop :=
  if vec then NamedVector.Bank base xs else NamedParse.Table xs

/-- Facts guaranteed by the byte scanner but not by an arbitrary list
    of tokens (e.g. a name token with an empty spelling). -/
def Lexeme : Token → Prop
  | .name x => NamedParse.Identifier x
  | .eol => False
  | _ => True

def Clean (ts : MarkedRow) : Prop := ∀ t ∈ erase ts, Lexeme t

variable {d : Dict} {m : Nat → Nat} {vec : Bool} {base xs ys : Names} {x : Bytes} {ts : MarkedRow}

private theorem valid_iff : Valid vec base xs ↔ xs.Nodup ∧ xs.length ≤ (cap vec).val ∧
    ∀ x ∈ xs, Register x ∧ x ∉ (if vec then base else []) := by
  cases vec
  · simp [Valid, NamedParse.Table, show (cap false).val = 26 from rfl]
  · rfl

theorem Valid.initial (v : Valid vec base (xs ++ ys)) : Valid vec base xs := by
  rw [valid_iff, List.nodup_append, List.length_append, List.forall_mem_append] at v
  exact valid_iff.mpr ⟨v.1.1, by omega, v.2.2.1⟩

theorem Valid.snoc : Valid vec base (xs ++ [x]) ↔
    Valid vec base xs ∧ Register x ∧ NamedVector.tag (scalars vec base xs) (groups vec xs) x = 0 ∧
      xs.length < (cap vec).val := by
  have fresh : (x ∉ scalars vec base xs ∧ x ∉ groups vec xs) ↔
      x ∉ (if vec then base else []) ∧ x ∉ xs := by
    cases vec <;> simp [scalars, groups]
  rw [valid_iff, valid_iff, NamedVector.tag_zero, fresh]
  simp only [List.nodup_append, List.forall_mem_append, List.forall_mem_singleton,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨⟨nd, _, distinct⟩, len, all, name, unbound⟩
    exact ⟨⟨nd, by omega, all⟩, name, ⟨unbound, fun h => distinct x h rfl⟩, len⟩
  · rintro ⟨⟨nd, _, all⟩, name, ⟨unbound, unused⟩, len⟩
    exact ⟨⟨nd, by simp, fun a h eq => unused (eq ▸ h)⟩, len, all, name, unbound⟩

theorem Valid.clean (ok : Valid vec base (xs ++ ys)) (spell : erase ts = ys.map Token.name) :
    Clean ts := by
  rw [valid_iff, List.forall_mem_append] at ok
  intro t inside
  rw [spell] at inside
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp inside
  exact (ok.2.2.2 x h).1.1

theorem valid_symbols (h : Symbols d (scalars vec base xs) (groups vec xs) m) :
    Valid vec base xs := by
  cases vec
  · exact h.table
  · exact h.bank

private theorem tag_snoc (ok : Valid vec base (xs ++ [x])) (y : Bytes) :
    NamedVector.tag (scalars vec base (xs ++ [x])) (groups vec (xs ++ [x])) y =
      if y = x then value vec xs.length else NamedVector.tag (scalars vec base xs) (groups vec xs) y := by
  have fresh := (Valid.snoc.mp ok).2.2.1
  cases vec
  · have miss : x ∉ xs := (NamedVector.tag_zero.mp fresh).1
    simpa only [scalars, groups, value, Bool.false_eq_true, ite_false, NamedVector.tag,
      (NamedParse.field_zero [] y).mpr (by simp), ite_true] using NamedParse.field_extend miss y
  · exact NamedVector.tag_extend fresh y

/-- A single `[name + 3]` write realizes the abstract update at every
    spelling. Injectivity is needed only for present dictionary entries. -/
theorem add_symbol (h : Symbols d (scalars vec base xs) (groups vec xs) m)
    (ok : Valid vec base (xs ++ [x])) (hit : d x ≠ 0) :
    Symbols d (scalars vec base (xs ++ [x])) (groups vec (xs ++ [x]))
      (Isa.upd m (d x + 3) (value vec xs.length)) := by
  refine ⟨?_, ?_, h.bounds, h.aligned, h.unique, ?_, ?_⟩
  · cases vec
    · exact ok
    · exact h.table
  · cases vec
    · simp [NamedVector.Bank, groups]
    · exact ok
  · intro y inside
    by_cases eq : y = x
    · exact eq.symm ▸ hit
    apply h.present
    cases vec <;> simpa [scalars, groups, eq] using inside
  · intro y present
    simp only [tag_snoc ok, Isa.upd, Nat.add_right_cancel_iff, h.home y present, h.name_eq present]

theorem map_names {ns vs : Names} (same : ns.map Token.name = vs.map Token.name) : ns = vs :=
  (List.map_inj_right (fun _ _ => Token.name.inj)).mp same

end FormLang.Stage2.RegisterGuest.Pass
