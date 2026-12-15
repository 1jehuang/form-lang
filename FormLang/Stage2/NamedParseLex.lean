import FormLang.Stage2.NamedParseWord

/-!
# Maximal byte runs in named scalar code

A separate span guard below rejects embedded NUL and non-ASCII even inside
comments. `Scans` is a relation on bytes, with explicit token boundaries.
CR and LF terminate comments, and both break lines. We keep all breaks here,
then discard empty rows. The scalar fragment only inspects the gap bit at
line start, where `cursor == start` prevents a leading gap from being set.
-/
namespace FormLang.Stage2.NamedParse

inductive Token where
  | name (spelling : Bytes)
  | lit (value : Nat)
  | sym (ascii : Nat)
  | eol
  deriving DecidableEq, Repr

abbrev Row := List Token

def Stops (P : Nat → Prop) : Bytes → Prop
  | [] => True
  | c :: _ => ¬P c

def Symbol (c : Nat) : Prop := 32 < c ∧ c ≠ 35 ∧ ¬Part c
def Space (c : Nat) : Prop := c = 32 ∨ c = 9 ∨ c = 11 ∨ c = 12
def Nonbreak (c : Nat) : Prop := c ≠ 10 ∧ c ≠ 13

/-- Full consumption. In particular a name cannot be split before a digit,
a decimal cannot stop early to escape a bound, and a comment never eats LF. -/
inductive Scans : Bytes → Row → Prop where
  | done : Scans [] []
  | name {c cs rest ts} (id : Identifier (c :: cs)) (stop : Stops Part rest)
      (tail : Scans rest ts) : Scans (c :: (cs ++ rest)) (.name (c :: cs) :: ts)
  | lit {c cs rest ts v} (word : Decimal (c :: cs) v) (stop : Stops Digit rest)
      (tail : Scans rest ts) : Scans (c :: (cs ++ rest)) (.lit v :: ts)
  | sym {c rest ts} (punct : Symbol c) (tail : Scans rest ts) :
      Scans (c :: rest) (.sym c :: ts)
  | comment {cs rest ts} (body : ∀ c ∈ cs, Nonbreak c) (stop : Stops Nonbreak rest)
      (tail : Scans rest ts) : Scans (35 :: (cs ++ rest)) ts
  | line {c rest ts} (br : c = 10 ∨ c = 13) (tail : Scans rest ts) :
      Scans (c :: rest) (.eol :: ts)
  | space {c rest ts} (gap : Space c) (tail : Scans rest ts) : Scans (c :: rest) ts

private def nonbreak (c : Nat) := c != 10 && c != 13

private theorem nonbreak_iff (c : Nat) : nonbreak c = true ↔ Nonbreak c := by
  simp [nonbreak, Nonbreak]

/-- One step per nonempty run or single delimiter byte. The fuel permits
structural recursion. `scan_iff` proves that one step per byte suffices. -/
private def scanN : Nat → Bytes → Option Row
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, c :: cs =>
    if initial c then
      (scanN fuel (cs.dropWhile part)).map (.name (c :: cs.takeWhile part) :: ·)
    else if digit c then
      (decimal (c :: cs.takeWhile digit)).bind fun v =>
        (scanN fuel (cs.dropWhile digit)).map (.lit v :: ·)
    else if c = 35 then scanN fuel (cs.dropWhile nonbreak)
    else if c = 10 ∨ c = 13 then (scanN fuel cs).map (.eol :: ·)
    else if c > 32 then (scanN fuel cs).map (.sym c :: ·)
    else if c = 32 ∨ 9 ≤ c ∧ c ≤ 13 then scanN fuel cs
    else none

def Span (xs : Bytes) : Prop :=
  0 < xs.length ∧ xs.length ≤ 131072 ∧ ∀ c ∈ xs, 0 < c ∧ c ≤ 127

/-- The file excludes the sentinel. The guest checks `p >= 655360` only
*after* its zero test, so exactly 131072 bytes at 524288 fit. -/
def scan (xs : Bytes) : Option Row :=
  if 0 < xs.length ∧ xs.length ≤ 131072 ∧ xs.all (fun c => 0 < c && c ≤ 127)
  then scanN xs.length xs else none

private theorem maximal {test : Nat → Bool} {P : Nat → Prop}
    (spec : ∀ c, test c = true ↔ P c) (xs : Bytes) :
    (∀ c ∈ xs.takeWhile test, P c) ∧ Stops P (xs.dropWhile test) := by
  refine ⟨fun c h => (spec c).mp (List.all_eq_true.mp List.all_takeWhile c h), ?_⟩
  cases e : xs.dropWhile test with
  | nil => trivial
  | cons c cs =>
    have h := List.head_dropWhile_not test (l := xs) (by rw [e]; simp)
    simp [e] at h
    exact fun yes => Bool.noConfusion (((spec c).mpr yes).symm.trans h)

private theorem cut {test : Nat → Bool} {P : Nat → Prop}
    (spec : ∀ c, test c = true ↔ P c) {xs ys : Bytes}
    (yes : ∀ c ∈ xs, P c) (stop : Stops P ys) :
    (xs ++ ys).takeWhile test = xs ∧ (xs ++ ys).dropWhile test = ys := by
  have all : ∀ c ∈ xs, test c := fun c h => (spec _).mpr (yes c h)
  rw [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
  cases ys with
  | nil => simp
  | cons c cs =>
    have neg : ¬test c := fun h => stop ((spec _).mp h)
    simp [neg]

private theorem scan_sound {fuel xs ts} (ok : scanN fuel xs = some ts) : Scans xs ts := by
  induction fuel generalizing xs ts with
  | zero => cases xs <;> simp [scanN] at ok; subst ts; exact .done
  | succ fuel ih =>
    cases xs with
    | nil => simp [scanN] at ok; subst ts; exact .done
    | cons c cs =>
      rw [scanN] at ok
      split at ok
      · rename_i h
        obtain ⟨tail, read, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨inside, stop⟩ := maximal part_iff cs
        simpa only [List.takeWhile_append_dropWhile] using
          Scans.name (c := c) ⟨(initial_iff _).mp h, inside⟩ stop (ih read)
      rename_i hi
      split at ok
      · obtain ⟨v, word, more⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨tail, read, rfl⟩ := Option.map_eq_some_iff.mp more
        simpa only [List.takeWhile_append_dropWhile] using
          Scans.lit ((decimal_iff _ _).mp word) (maximal digit_iff cs).2 (ih read)
      rename_i hd
      split at ok
      · subst c
        obtain ⟨body, stop⟩ := maximal nonbreak_iff cs
        simpa only [List.takeWhile_append_dropWhile] using Scans.comment body stop (ih ok)
      rename_i hc
      split at ok
      · rename_i h
        obtain ⟨tail, read, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .line h (ih read)
      rename_i hn
      split at ok
      · rename_i h
        obtain ⟨tail, read, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .sym ⟨h, hc, fun hp => hp.elim (fun h => hi ((initial_iff _).mpr h))
          (fun h => hd ((digit_iff _).mpr h))⟩ (ih read)
      split at ok
      · exact .space (by unfold Space; omega) (ih ok)
      contradiction

private theorem scan_complete {xs ts} (h : Scans xs ts) (fuel : Nat) (room : xs.length ≤ fuel) :
    scanN fuel xs = some ts := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @name c cs rest ts id stop _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨head, inside⟩ := id
      obtain ⟨take, drop⟩ := cut part_iff inside stop
      simp only [List.length_cons, List.length_append] at room
      rw [scanN, ite_eq_left ((initial_iff c).mpr head), take, drop, ih fuel (by omega)]
      rfl
  | @lit c cs rest ts v word stop _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨head, inside⟩ := List.forall_mem_cons.mp word.2.2.1
      obtain ⟨take, drop⟩ := cut digit_iff inside stop
      have hn : ¬initial c := by rw [initial_iff]; unfold Digit at head; unfold Initial; omega
      simp only [List.length_cons, List.length_append] at room
      rw [scanN, ite_eq_right hn, ite_eq_left ((digit_iff _).mpr head), take,
        (decimal_iff _ _).mpr word, Option.bind_some, drop, ih fuel (by omega)]
      rfl
  | @comment cs rest ts body stop _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      simp only [List.length_cons, List.length_append] at room
      rw [scanN, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl,
        (cut nonbreak_iff body stop).2, ih fuel (by omega)]
  | @sym c rest ts punct _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      obtain ⟨large, other, no⟩ := punct
      have ni : ¬initial c := fun h => no (.inl ((initial_iff _).mp h))
      have nd : ¬digit c := fun h => no (.inr ((digit_iff _).mp h))
      rw [scanN, ite_eq_right ni, ite_eq_right nd, ite_eq_right other,
        ite_eq_right (by omega), ite_eq_left large, ih fuel (Nat.le_of_succ_le_succ room)]
      rfl
  | line br _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rcases br with rfl | rfl <;> simp [scanN, initial, digit, ih fuel (Nat.le_of_succ_le_succ room)]
  | space gap _ ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      rcases gap with rfl | rfl | rfl | rfl <;>
        simp [scanN, initial, digit, ih fuel (Nat.le_of_succ_le_succ room)]

theorem scan_iff (xs : Bytes) (ts : Row) : scan xs = some ts ↔ Span xs ∧ Scans xs ts := by
  have guard : (0 < xs.length ∧ xs.length ≤ 131072 ∧ xs.all (fun c => 0 < c && c ≤ 127)) ↔
      Span xs := by simp [Span, List.all_eq_true]
  unfold scan
  split
  · rename_i h
    exact ⟨fun ok => ⟨guard.mp h, scan_sound ok⟩, fun k => scan_complete k.2 _ (Nat.le_refl _)⟩
  · rename_i h
    simp [mt guard.mpr h]

theorem Scans.unique {xs ts us} (h : Scans xs ts) (k : Scans xs us) : ts = us :=
  Option.some.inj ((scan_complete h _ (Nat.le_refl _)).symm.trans
    (scan_complete k _ (Nat.le_refl _)))

/-- `line_feed` and `terminated`: trailing nonempty text is a row even if
no line break precedes the sentinel. Empty rows, including the LF after a
CR in CRLF, have no tokens and are omitted. -/
def rows (ts : Row) : List Row := (ts.splitOn .eol).filter (!·.isEmpty)

end FormLang.Stage2.NamedParse
