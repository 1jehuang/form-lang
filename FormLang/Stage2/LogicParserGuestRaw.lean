import FormLang.Stage2.LogicParserGuestStreams

/-! Slot 12 defers the rejection of unused punctuation and invalid numbers.
In particular a number followed by byte 14 gets a numeric word, not 127.
It is the following unused punctuation that prevents a strict token stream.
`RawLex.iff` recovers the exact specification, without a character-set or
well-formedness hypothesis on the input. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Token Tokens Lex Piece space letter digit initial punctuation decimal delimiter)

/-- LF or NUL in the physical window, never part of the byte slice. -/
def nextByte (cs : Bytes) (stop : Nat) := cs.headD stop

def symbol (c : Nat) := (punctuation c).elim (Raw.bad c) Raw.good

def numeric (ds : Bytes) (next : Nat) : Raw :=
  if ds.length ≤ 5 ∧ (next = 59 ∨ next ≤ 32) then .good (.number (decimal ds)) else .bad 127

inductive RawPiece : Nat → Bytes → Raw → Bytes → Prop where
  | name {c tail rest} : initial c = true → LogicSource.Run letter tail rest →
      RawPiece c (tail ++ rest) (.good (.name (c :: tail))) rest
  | number {c ds rest} : digit c = true → LogicSource.Run digit ds rest →
      RawPiece c (ds ++ rest) (numeric (c :: ds) (nextByte rest 0)) rest
  | arrow {rest} : RawPiece 45 (62 :: rest) (.good .arrow) rest
  | mark {c rest} : initial c = false → digit c = false → c ≠ 45 → 14 ≤ c → c < 128 →
      RawPiece c rest (symbol c) rest

inductive RawLex : Bytes → List Raw → Prop where
  | nil : RawLex [] []
  | space {c cs xs} : LogicSource.space c = true → RawLex cs xs → RawLex (c :: cs) xs
  | token {c cs x rest xs} : LogicSource.space c = false → RawPiece c cs x rest → RawLex rest xs →
      RawLex (c :: cs) (x :: xs)

variable {c stop : Nat} {cs ds rest : Bytes} {t : Token} {ts : Tokens} {x : Raw} {xs : List Raw}

theorem numeric.boundary (ds rest : Bytes) (small : stop ≤ 32) :
    numeric ds (nextByte rest stop) = numeric ds (nextByte rest 0) := by
  cases rest with
  | nil => simp [numeric,nextByte,small]
  | cons => rfl

theorem raw_run (p : Nat → Bool) (cs : Bytes) :
    LogicSource.Run p (cs.takeWhile p) (cs.dropWhile p) := by
  refine ⟨List.all_eq_true.mp List.all_takeWhile,?_⟩
  intro c tail eq
  have h := List.head?_dropWhile_not p cs
  rw [eq] at h; exact h

private theorem split_run {p} (r : LogicSource.Run p ds rest) :
    (ds ++ rest).takeWhile p = ds ∧ (ds ++ rest).dropWhile p = rest := by
  rw [List.takeWhile_append_of_pos r.all, List.dropWhile_append_of_pos r.all]
  cases rest with
  | nil => simp
  | cons c cs => simp [r.stop c cs rfl]

private def nextRaw (c : Nat) (cs : Bytes) : Raw × Bytes :=
  if initial c then (.good (.name (c :: cs.takeWhile letter)), cs.dropWhile letter)
  else if digit c then
    let rest := cs.dropWhile digit
    (numeric (c :: cs.takeWhile digit) (nextByte rest 0), rest)
  else if c = 45 then (.good .arrow,cs.tail)
  else (symbol c,cs)

private theorem RawPiece.next (part : RawPiece c cs x rest) : nextRaw c cs = (x,rest) := by
  cases part with
  | name start run => simp [nextRaw,start,(split_run run).1,(split_run run).2]
  | number start run =>
    have notName : initial c = false := by simp [initial,digit] at *; omega
    simp [nextRaw,notName,start,(split_run run).1,(split_run run).2]
  | arrow => rfl
  | mark noName noDigit notArrow => simp [nextRaw,noName,noDigit,notArrow]

private theorem raw_piece (part : Piece c cs t rest) : RawPiece c cs (.good t) rest := by
  cases part with
  | name start run => exact .name start run
  | @number _ ds rest start run size term =>
    have sep : nextByte rest 0 = 59 ∨ nextByte rest 0 ≤ 32 := by
      cases rest <;> simp [nextByte,delimiter,space] at * <;> omega
    simpa only [numeric,ite_eq_left (show (c :: ds).length ≤ 5 ∧ _ from ⟨size,sep⟩)] using
      RawPiece.number start run
  | arrow => exact .arrow
  | mark found =>
    unfold punctuation at found
    split at found <;> cases found <;> apply RawPiece.mark <;> decide

theorem RawPiece.suffix_lex (part : RawPiece c cs x rest) (ns : space c = false)
    (strict : Lex (c :: cs) ts) : ∃ us, Lex rest us := by
  cases strict with
  | space sp => rw [sp] at ns; contradiction
  | token _ head tail =>
    have eq := (Prod.mk.inj (part.next.symm.trans (raw_piece head).next)).2
    rw [eq]; exact ⟨_,tail⟩

private theorem delimiter_of_tail (tail : Lex rest ts)
    (sep : nextByte rest 0 = 59 ∨ nextByte rest 0 ≤ 32) : delimiter rest = true := by
  cases tail with
  | nil => rfl
  | space sp _ => simp [delimiter,sp]
  | @token c cs t after ts _ part _ =>
    change c = 59 ∨ c ≤ 32 at sep
    have high : 32 < c := by
      cases part with
      | name first _ => simp [initial] at first; omega
      | number first _ _ _ => simp [digit] at first; omega
      | arrow => decide
      | mark found => unfold punctuation at found; split at found <;> cases found <;> decide
    rw [show c = 59 by omega]; rfl

private theorem RawPiece.strict (part : RawPiece c cs x rest) (tail : Lex rest ts)
    (good : x = .good t) : Piece c cs t rest := by
  cases part with
  | name start run => cases good; exact .name start run
  | arrow => cases good; exact .arrow
  | number start run =>
    unfold numeric at good
    split at good <;> try contradiction
    rename_i yes
    cases good
    exact .number start run yes.1 (delimiter_of_tail tail yes.2)
  | mark =>
    unfold symbol at good
    cases eq : punctuation c <;> rw [eq] at good <;> cases good
    exact .mark eq

theorem RawLex.strict (raw : RawLex cs (ts.map Raw.good)) : Lex cs ts := by
  generalize eq : ts.map Raw.good = xs at raw
  induction raw generalizing ts with
  | nil => cases ts <;> cases eq; exact .nil
  | space sp _ ih => exact .space sp (ih eq)
  | token ns part _ ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      have rest := ih tail
      exact .token ns (part.strict rest head.symm) rest

theorem RawLex.of_strict (lex : Lex cs ts) : RawLex cs (ts.map Raw.good) := by
  induction lex with
  | nil => exact .nil
  | space sp _ ih => exact .space sp ih
  | token ns part _ ih => exact .token ns (raw_piece part) ih

theorem RawLex.unique {ys} (a : RawLex cs xs) (b : RawLex cs ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | space sp _ ih => cases b with
    | space _ rest => exact ih rest
    | token ns => rw [sp] at ns; contradiction
  | token ns part _ ih => cases b with
    | space sp => rw [sp] at ns; contradiction
    | token _ other rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (part.next.symm.trans other.next)
      rw [ih rest]

/-- Once the guest scan is known, exact lexical success is equivalent to
there being no deferred error token, with every spelling and value fixed. -/
theorem RawLex.iff (raw : RawLex cs xs) :
    LogicSource.lex cs = some ts ↔ xs = ts.map Raw.good :=
  ⟨fun ok => raw.unique (of_strict (LogicSource.lex_iff.mp ok)),
   fun eq => LogicSource.lex_iff.mpr (RawLex.strict (eq ▸ raw))⟩

end FormLang.Stage2.LogicParserGuest
