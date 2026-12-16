import FormLang.Stage2.NamedParseExpr

/-!
# Keeping the gap bit of the named lexer

`NamedParse.scan` checks the original span, names and decimal words. Its
result erases whitespace, which is adequate for assignments but not for
labels and branches. Attach one extra bit per token. A gap can be set only
after a token on this line. Breaks always clear it, even after comments.
`Tracks` states the joint contract directly on the original bytes.
-/
namespace FormLang.Stage2.NamedControl
open NamedParse

abbrev Marked := Token × Bool
abbrev MarkedRow := List Marked

def erase (ts : MarkedRow) : Row := ts.map Prod.fst

def gap : MarkedRow → Bool
  | [] => false
  | (_, g) :: _ => g

/-- `dirty` means `cursor != start`, i.e. there is a token on the line.
Line breaks are retained for splitting and never inspected as operators. -/
inductive Tracks : Bool → Bool → Bytes → MarkedRow → Prop where
  | done {dirty g} : Tracks dirty g [] []
  | name {dirty g c cs rest ts} (id : Identifier (c :: cs)) (stop : Stops Part rest)
      (tail : Tracks true false rest ts) :
      Tracks dirty g (c :: (cs ++ rest)) ((.name (c :: cs), g) :: ts)
  | lit {dirty g c cs rest ts v} (word : Decimal (c :: cs) v) (stop : Stops Digit rest)
      (tail : Tracks true false rest ts) :
      Tracks dirty g (c :: (cs ++ rest)) ((.lit v, g) :: ts)
  | sym {dirty g c rest ts} (punct : Symbol c) (tail : Tracks true false rest ts) :
      Tracks dirty g (c :: rest) ((.sym c, g) :: ts)
  | comment {dirty g cs rest ts} (body : ∀ c ∈ cs, Nonbreak c) (stop : Stops Nonbreak rest)
      (tail : Tracks dirty g rest ts) : Tracks dirty g (35 :: (cs ++ rest)) ts
  | line {dirty g c rest ts} (br : c = 10 ∨ c = 13) (tail : Tracks false false rest ts) :
      Tracks dirty g (c :: rest) ((.eol, false) :: ts)
  | space {dirty g c rest ts} (space : Space c) (tail : Tracks dirty dirty rest ts) :
      Tracks dirty g (c :: rest) ts

variable {dirty g : Bool} {xs : Bytes} {ts : MarkedRow}

theorem Tracks.scans (h : Tracks dirty g xs ts) : Scans xs (erase ts) := by
  induction h with
  | done => exact .done
  | name id stop _ ih => exact .name id stop ih
  | lit word stop _ ih => exact .lit word stop ih
  | sym punct _ ih => exact .sym punct ih
  | line br _ ih => exact .line br ih
  | comment body stop _ ih => exact .comment body stop ih
  | space sp _ ih => exact .space sp ih

private theorem exists_tracks {us : Row} (h : Scans xs us) (dirty g : Bool) :
    ∃ ts, Tracks dirty g xs ts := by
  induction h generalizing dirty g with
  | done => exact ⟨_, .done⟩
  | name id stop _ ih => exact ⟨_, .name id stop (ih true false).choose_spec⟩
  | lit word stop _ ih => exact ⟨_, .lit word stop (ih true false).choose_spec⟩
  | sym punct _ ih => exact ⟨_, .sym punct (ih true false).choose_spec⟩
  | line br _ ih => exact ⟨_, .line br (ih false false).choose_spec⟩
  | comment body stop _ ih => exact ⟨_, .comment body stop (ih dirty g).choose_spec⟩
  | space sp _ ih => exact ⟨_, .space sp (ih dirty dirty).choose_spec⟩

private def notBreak (c : Nat) : Bool := c != 10 && c != 13

private def spaceByte (c : Nat) : Bool := c == 32 || c == 9 || c == 11 || c == 12

/-- Walk the already checked tokens and bytes together. One unit of fuel
per byte suffices, including on lines containing only spaces and comments. -/
private def attach : Nat → Bool → Bool → Bytes → Row → MarkedRow
  | 0, _, _, _, _ | _+1, _, _, [], _ => []
  | fuel+1, dirty, g, c :: cs, us =>
    if c = 35 then attach fuel dirty g (cs.dropWhile notBreak) us
    else if spaceByte c then attach fuel dirty dirty cs us
    else match us with
    | [] => []
    | .name x :: tail => (.name x, g) :: attach fuel true false (cs.dropWhile part) tail
    | .lit v :: tail => (.lit v, g) :: attach fuel true false (cs.dropWhile digit) tail
    | .sym b :: tail => (.sym b, g) :: attach fuel true false cs tail
    | .eol :: tail => (.eol, false) :: attach fuel false false cs tail

private theorem skip {test : Nat → Bool} {P : Nat → Prop} {cs rest : Bytes}
    (spec : ∀ c, test c = true ↔ P c) (body : ∀ c ∈ cs, P c) (stop : Stops P rest) :
    (cs ++ rest).dropWhile test = rest := by
  rw [List.dropWhile_append_of_pos (fun c h => (spec c).mpr (body c h))]
  cases rest with
  | nil => rfl
  | cons c cs =>
    have no : ¬test c := fun h => stop ((spec c).mp h)
    simp [no]

private theorem marked (h : Tracks dirty g xs ts) (fuel : Nat) (room : xs.length ≤ fuel) :
    attach fuel dirty g xs (erase ts) = ts := by
  have high (c : Nat) (gt : 32 < c) : ¬spaceByte c := by simp [spaceByte]; omega
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @name _ _ c cs rest ts id stop _ ih =>
    obtain ⟨initial, chars⟩ := id
    unfold Initial at initial
    cases fuel with
    | zero => simp at room
    | succ f =>
      simp only [List.length_cons, List.length_append] at room
      rw [attach.eq_def]
      dsimp only [erase, List.map_cons]
      rw [ite_eq_right (by omega), ite_eq_right (high c (by omega)), skip part_iff chars stop]
      exact congrArg ((Token.name (c :: cs), _) :: ·) (ih f (by omega))
  | @lit _ _ c cs rest ts v word stop _ ih =>
    obtain ⟨hd, chars⟩ := List.forall_mem_cons.mp word.2.2.1
    unfold Digit at hd
    cases fuel with
    | zero => simp at room
    | succ f =>
      simp only [List.length_cons, List.length_append] at room
      rw [attach.eq_def]
      dsimp only [erase, List.map_cons]
      rw [ite_eq_right (by omega), ite_eq_right (high c (by omega)), skip digit_iff chars stop]
      exact congrArg ((Token.lit v, _) :: ·) (ih f (by omega))
  | @sym _ _ c rest ts punct _ ih =>
    cases fuel with
    | zero => simp at room
    | succ f =>
      rw [attach.eq_def]
      dsimp only [erase, List.map_cons]
      rw [ite_eq_right punct.2.1, ite_eq_right (high c punct.1)]
      exact congrArg ((Token.sym c, _) :: ·) (ih f (Nat.le_of_succ_le_succ room))
  | comment body stop _ ih =>
    cases fuel with
    | zero => simp at room
    | succ f =>
      simp only [List.length_cons, List.length_append] at room
      rw [attach.eq_def]
      dsimp only
      rw [ite_eq_left rfl, skip (P := Nonbreak) (by simp [notBreak, Nonbreak]) body stop]
      exact ih f (by omega)
  | line br _ ih =>
    cases fuel with
    | zero => simp at room
    | succ f =>
      rcases br with rfl | rfl <;>
        exact congrArg ((Token.eol, false) :: ·) (ih f (Nat.le_of_succ_le_succ room))
  | space sp _ ih =>
    cases fuel with
    | zero => simp at room
    | succ f =>
      rcases sp with rfl | rfl | rfl | rfl <;> exact ih f (Nat.le_of_succ_le_succ room)

def scan (xs : Bytes) : Option MarkedRow :=
  (NamedParse.scan xs).map (attach xs.length false false xs)

theorem scan_iff : scan xs = some ts ↔ Span xs ∧ Tracks false false xs ts := by
  rw [scan, Option.map_eq_some_iff]
  constructor
  · rintro ⟨us, ok, rfl⟩
    obtain ⟨span, plain⟩ := (NamedParse.scan_iff _ _).mp ok
    obtain ⟨ms, h⟩ := exists_tracks plain false false
    rw [plain.unique h.scans, marked h _ (Nat.le_refl _)]
    exact ⟨span, h⟩
  · rintro ⟨span, h⟩
    exact ⟨erase ts, (NamedParse.scan_iff _ _).mpr ⟨span, h.scans⟩, marked h _ (Nat.le_refl _)⟩

def rows (ts : MarkedRow) : List MarkedRow := (ts.splitOn (.eol, false)).filter (!·.isEmpty)

end FormLang.Stage2.NamedControl
