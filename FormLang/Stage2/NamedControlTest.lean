import FormLang.Stage2.NamedControlCore
import FormLang.Stage2.NamedControlLex

/-!
# Exact comparison grammar on gap-marked token lists

`if` needs whitespace before the first expression. Whitespace around the
operator is optional but its second byte must be adjacent. Each side is a
complete named expression and the two expression lists are non-overlapping.
-/
namespace FormLang.Stage2.NamedControl
open NamedScalar NamedParse

/-- `g` accounts for whitespace before the operator, not within it. -/
def Cmp.spelling (c : Cmp) (g : Bool) : MarkedRow :=
  match c with
  | .lt => [(.sym 60, g)]
  | .gt => [(.sym 62, g)]
  | .le => [(.sym 60, g), (.sym 61, false)]
  | .ge => [(.sym 62, g), (.sym 61, false)]
  | .ne => [(.sym 33, g), (.sym 61, false)]
  | .eq => [(.sym 61, g), (.sym 61, false)]

def readCmp : MarkedRow → Option Cmp
  | [(.sym 60, _)] => some .lt
  | [(.sym 62, _)] => some .gt
  | [(.sym 60, _), (.sym 61, false)] => some .le
  | [(.sym 62, _), (.sym 61, false)] => some .ge
  | [(.sym 33, _), (.sym 61, false)] => some .ne
  | [(.sym 61, _), (.sym 61, false)] => some .eq
  | _ => none

theorem readCmp_iff (ts : MarkedRow) (c : Cmp) :
    readCmp ts = some c ↔ ∃ g, ts = c.spelling g := by
  constructor
  · unfold readCmp; split <;> intro h <;> cases h <;> exact ⟨_, rfl⟩
  · rintro ⟨g, rfl⟩; cases c <;> rfl

private def comparison : Marked → Bool
  | (.sym c, _) => c == 33 || c == 60 || c == 61 || c == 62
  | _ => false

private def ordinary (t : Marked) := !comparison t

private def parts (ts : MarkedRow) : MarkedRow × MarkedRow × MarkedRow :=
  let rest := ts.dropWhile ordinary
  (ts.takeWhile ordinary, rest.takeWhile comparison, rest.dropWhile comparison)

private theorem rejoin (ts : MarkedRow) : ts = (parts ts).1 ++ (parts ts).2.1 ++ (parts ts).2.2 := by
  simp [parts]

variable {ns : Names} {ts xs ys : MarkedRow}

private theorem plain {e : Expr ns.length true} (spell : erase ts = expression ns e) :
    ∀ t ∈ ts, ordinary t = true := by
  rintro ⟨t, g⟩ h
  have mem : t ∈ erase ts := List.mem_map_of_mem (f := Prod.fst) h
  rw [spell] at mem
  have tok := expression_tokens _ _ _ mem
  cases t with
  | sym c =>
    simp only [ExprToken] at tok
    rcases tok with rfl | rfl | rfl | rfl <;> rfl
  | _ => rfl

private theorem parts_exact {a b : Expr ns.length true}
    (left : erase xs = expression ns a) (right : erase ys = expression ns b) (c : Cmp) (g : Bool) :
    parts (xs ++ c.spelling g ++ ys) = (xs, c.spelling g, ys) := by
  have stop : ys.takeWhile comparison = [] ∧ ys.dropWhile comparison = ys := by
    cases ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons t ts =>
      have no : ¬comparison t := by simpa [ordinary] using plain right t (.head _)
      exact ⟨List.takeWhile_cons_of_neg no, List.dropWhile_cons_of_neg no⟩
  unfold parts
  rw [List.append_assoc, List.dropWhile_append_of_pos (plain left),
    List.takeWhile_append_of_pos (plain left)]
  cases c <;> simp [Cmp.spelling, ordinary, comparison, stop.1, stop.2]

/-- This grammar does not mention the parser or a split position. -/
def TestForm (ns : Names) (ts : MarkedRow) (a : Test ns.length) : Prop :=
  ∃ xs ys g, ts = xs ++ a.cmp.spelling g ++ ys ∧ gap xs = true ∧
    erase xs = expression ns a.lhs ∧ erase ys = expression ns a.rhs

def readTest (ns : Names) (ts : MarkedRow) : Option (Test ns.length) :=
  let (xs, op, ys) := parts ts
  if gap xs then
    (readExpr ns (erase xs)).bind fun x => (readCmp op).bind fun c =>
      (readExpr ns (erase ys)).map (Test.mk x c)
  else none

theorem readTest_iff (unique : ns.Nodup) (a : Test ns.length) :
    readTest ns ts = some a ↔ TestForm ns ts a := by
  constructor
  · intro ok
    unfold readTest at ok
    dsimp only at ok
    split at ok
    · rename_i space
      obtain ⟨x, l, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨c, op, rest⟩ := Option.bind_eq_some_iff.mp more
      obtain ⟨y, r, rfl⟩ := Option.map_eq_some_iff.mp rest
      obtain ⟨g, cmp⟩ := (readCmp_iff _ _).mp op
      exact ⟨_, _, g, (rejoin ts).trans (by rw [cmp]), space,
        (readExpr_iff unique _ _).mp l, (readExpr_iff unique _ _).mp r⟩
    · contradiction
  · rintro ⟨xs, ys, g, rfl, space, l, r⟩
    rw [readTest, parts_exact l r]
    dsimp only
    rw [ite_eq_left space, (readExpr_iff unique _ _).mpr l,
      (readCmp_iff _ _).mpr ⟨g, rfl⟩, (readExpr_iff unique _ _).mpr r]
    rfl

/-- The last two tokens are both names and both require a preceding gap.
A trailing comment has already been separated by the lexer. -/
def IfForm (ns : Names) (ts : MarkedRow) (a : Test ns.length) (x : Bytes) : Prop :=
  ∃ body, ts = (.name ifKey, false) :: (body ++ [(.name gotoKey, true), (.name x, true)]) ∧
    TestForm ns body a

private def condition : MarkedRow → Option (MarkedRow × Bytes)
  | (.name k, false) :: tail =>
    match tail.reverse with
    | (.name x, true) :: (.name j, true) :: body =>
      if k = ifKey ∧ j = gotoKey then some (body.reverse, x) else none
    | _ => none
  | _ => none

private theorem condition_iff (body : MarkedRow) (x : Bytes) :
    condition ts = some (body, x) ↔
      ts = (.name ifKey, false) :: (body ++ [(.name gotoKey, true), (.name x, true)]) := by
  constructor
  · intro ok
    unfold condition at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i eq
    split at ok <;> try contradiction
    rename_i keys
    obtain ⟨rfl, rfl⟩ := keys
    cases ok
    rw [List.cons.injEq, ← List.reverse_inj, eq]
    simp
  · rintro rfl; simp [condition]

def readIf (ns : Names) (ts : MarkedRow) : Option (Test ns.length × Bytes) :=
  (condition ts).bind fun (body, x) => (readTest ns body).map (·, x)

theorem readIf_iff (unique : ns.Nodup) (a : Test ns.length) (x : Bytes) :
    readIf ns ts = some (a, x) ↔ IfForm ns ts a x := by
  rw [readIf, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨body, y⟩, pair, test⟩
    obtain ⟨b, ok, eq⟩ := Option.map_eq_some_iff.mp test
    cases eq
    exact ⟨body, (condition_iff _ _).mp pair, (readTest_iff unique _).mp ok⟩
  · rintro ⟨body, eq, form⟩
    exact ⟨(body, x), (condition_iff _ _).mpr eq,
      Option.map_eq_some_iff.mpr ⟨_, (readTest_iff unique _).mpr form, rfl⟩⟩

end FormLang.Stage2.NamedControl
