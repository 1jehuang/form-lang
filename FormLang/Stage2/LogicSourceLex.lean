import Init

/-!
The two byte slices of `bootstrap/logic_source.form`, without the separating
LF or terminating NUL. We keep exact spellings, not guest trie addresses.
Unused punctuation and the guest's bad-number token are rejected immediately:
neither belongs to the statement or tactic grammar.
-/
namespace FormLang.Stage2.LogicSource

abbrev Bytes := List Nat

def ascii (s : String) : Bytes := s.toList.map Char.toNat

/-- Little-endian base 256 with a final marker, independent of any interner
or of which declarations have been read. Even a last zero byte is retained. -/
def ident : List Nat → Nat
  | [] => 1
  | c :: cs => c + 256 * ident cs

private theorem ident_pos (w : Bytes) : 0 < ident w := by
  induction w <;> rw [ident] <;> omega

theorem ident_injective {a b : Bytes} (ha : ∀ c ∈ a, c < 256) (hb : ∀ c ∈ b, c < 256)
    (eq : ident a = ident b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons d ds => have := ident_pos ds; rw [ident, ident] at eq; omega
  | cons c cs ih =>
    cases b with
    | nil => have := ident_pos cs; rw [ident, ident] at eq; omega
    | cons d ds =>
      have hc := ha c (by simp)
      have hd := hb d (by simp)
      rw [ident, ident] at eq
      rw [List.cons.injEq]
      exact ⟨by omega, ih (fun i hi => ha i (.tail _ hi))
        (fun i hi => hb i (.tail _ hi)) (by omega)⟩

def initial (c : Nat) : Bool := decide (c = 95 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122)
def digit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)
def letter (c : Nat) : Bool := initial c || digit c
def space (c : Nat) : Bool := decide (c = 9 ∨ 11 ≤ c ∧ c ≤ 13 ∨ c = 32)

def Identifier (w : Bytes) : Prop :=
  ∃ c cs, w = c :: cs ∧ initial c = true ∧ ∀ d ∈ cs, letter d = true

theorem Identifier.bounds {w : Bytes} (ok : Identifier w) : ∀ c ∈ w, 48 ≤ c ∧ c < 128 := by
  obtain ⟨c, cs, rfl, start, more⟩ := ok
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h
  · simp [initial] at start; omega
  · have := more d h
    simp [letter, initial, digit] at this
    omega

theorem ident_inj {a b : Bytes} (ha : Identifier a) (hb : Identifier b) :
    ident a = ident b ↔ a = b :=
  ⟨ident_injective (fun c h => Nat.lt_trans (ha.bounds c h).2 (by decide))
    (fun c h => Nat.lt_trans (hb.bounds c h).2 (by decide)), congrArg ident⟩

inductive Token where
  | name (spelling : Bytes)
  | number (value : Nat)
  | left | right | openList | closeList | comma | dot | semi | amp | arrow
  deriving DecidableEq, Repr

abbrev Tokens := List Token

def decimal (ds : Bytes) : Nat := ds.foldl (fun n c => 10 * n + (c - 48)) 0

def delimiter : Bytes → Bool
  | [] => true
  | c :: _ => c == 59 || space c

def punctuation : Nat → Option Token
  | 40 => some .left
  | 41 => some .right
  | 91 => some .openList
  | 93 => some .closeList
  | 44 => some .comma
  | 46 => some .dot
  | 59 => some .semi
  | 38 => some .amp
  | _ => none

/-- `w` is the maximal run satisfying `p` before `rest`. -/
structure Run (p : Nat → Bool) (w rest : Bytes) : Prop where
  all : ∀ c ∈ w, p c = true
  stop : ∀ c cs, rest = c :: cs → p c = false

private theorem run_take (p : Nat → Bool) (cs : Bytes) :
    Run p (cs.takeWhile p) (cs.dropWhile p) := by
  refine ⟨List.all_eq_true.mp List.all_takeWhile, ?_⟩
  intro c tail eq
  have stop := List.head?_dropWhile_not p cs
  rw [eq] at stop
  exact stop

private theorem Run.split {p w rest} (h : Run p w rest) :
    (w ++ rest).takeWhile p = w ∧ (w ++ rest).dropWhile p = rest := by
  rw [List.takeWhile_append_of_pos h.all, List.dropWhile_append_of_pos h.all]
  cases rest with
  | nil => simp
  | cons c cs => simp [h.stop c cs rfl]

/-- A single significant token at the start of `c :: cs`, followed by `rest`.
The second byte of `->` must be adjacent. A decimal run has at most five
bytes and cannot be glued to a second argument (e.g. `at 1k`). -/
inductive Piece : Nat → Bytes → Token → Bytes → Prop where
  | name {c w rest} : initial c = true → Run letter w rest →
      Piece c (w ++ rest) (.name (c :: w)) rest
  | number {c ds rest} : digit c = true → Run digit ds rest → ds.length < 5 →
      delimiter rest = true → Piece c (ds ++ rest) (.number (decimal (c :: ds))) rest
  | arrow {rest} : Piece 45 (62 :: rest) .arrow rest
  | mark {c t rest} : punctuation c = some t → Piece c rest t rest

def nextToken (c : Nat) (cs : Bytes) : Option (Token × Bytes) :=
  if initial c then some (.name (c :: cs.takeWhile letter), cs.dropWhile letter)
  else if digit c then
    let ds := cs.takeWhile digit
    let rest := cs.dropWhile digit
    if ds.length < 5 ∧ delimiter rest then some (.number (decimal (c :: ds)), rest) else none
  else if c = 45 then
    match cs with
    | 62 :: rest => some (.arrow, rest)
    | _ => none
  else (punctuation c).map (·, cs)

theorem nextToken_iff {c cs t rest} : nextToken c cs = some (t, rest) ↔ Piece c cs t rest := by
  constructor
  · intro ok
    unfold nextToken at ok
    split at ok
    · cases ok
      simpa only [List.takeWhile_append_dropWhile] using Piece.name ‹_› (run_take letter cs)
    split at ok
    · dsimp only at ok
      split at ok <;> try contradiction
      rename_i h
      cases ok
      simpa only [List.takeWhile_append_dropWhile] using
        Piece.number ‹_› (run_take digit cs) h.1 h.2
    split at ok
    · subst c
      split at ok <;> try contradiction
      cases ok
      exact .arrow
    · obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact .mark found
  · intro piece
    cases piece with
    | name start more => simp [nextToken, start, more.split.1, more.split.2]
    | number start more size term =>
      have notName : initial c = false := by simp [initial, digit] at *; omega
      simp [nextToken, notName, start, more.split.1, more.split.2, size, term]
    | arrow => rfl
    | mark found =>
      unfold punctuation at found
      split at found <;> cases found <;> rfl

private theorem Piece.suffix {c cs t rest} (h : Piece c cs t rest) : ∃ w, cs = w ++ rest := by
  cases h with
  | name | number => exact ⟨_, rfl⟩
  | arrow => exact ⟨[62], rfl⟩
  | mark => exact ⟨[], rfl⟩

inductive Lex : Bytes → Tokens → Prop where
  | nil : Lex [] []
  | space {c cs ts} : LogicSource.space c = true → Lex cs ts → Lex (c :: cs) ts
  | token {c cs t rest ts} : LogicSource.space c = false → Piece c cs t rest → Lex rest ts →
      Lex (c :: cs) (t :: ts)

/-- Every emitted identifier comes from an actual maximal run of source bytes. -/
theorem Lex.spelling {cs ts w} (h : Lex cs ts) (mem : .name w ∈ ts) :
    Identifier w ∧ ∃ pre rest, cs = pre ++ w ++ rest ∧ Run letter w.tail rest := by
  induction h with
  | nil => contradiction
  | @space c _ _ _ _ ih =>
    obtain ⟨id, pre, rest, rfl, run⟩ := ih mem
    exact ⟨id, c :: pre, rest, rfl, run⟩
  | @token c cs t rest ts _ piece _ ih =>
    rcases List.mem_cons.mp mem with first | later
    · cases first
      cases piece with
      | name start run => exact ⟨⟨_, _, rfl, start, run.all⟩, [], _, rfl, run⟩
      | mark found => unfold punctuation at found; split at found <;> cases found
    · obtain ⟨pre, rfl⟩ := piece.suffix
      obtain ⟨id, pre', rest', rfl, run⟩ := ih later
      exact ⟨id, c :: (pre ++ pre'), rest', by simp, run⟩

private def scan : Nat → Bytes → Tokens → Option Tokens
  | _, [], acc => some acc.reverse
  | 0, _ :: _, _ => none
  | n+1, c :: cs, acc =>
    if space c then scan n cs acc
    else match nextToken c cs with
    | some (t, rest) => scan n rest (t :: acc)
    | none => none

def lex (cs : Bytes) : Option Tokens := scan cs.length cs []

private theorem scan_sound {n cs acc out} (ok : scan n cs acc = some out) :
    ∃ ts, Lex cs ts ∧ acc.reverse ++ ts = out := by
  induction n generalizing cs acc with
  | zero =>
    cases cs <;> rw [scan] at ok <;> try contradiction
    exact ⟨[], .nil, by simpa using ok⟩
  | succ n ih =>
    cases cs with
    | nil => rw [scan] at ok; exact ⟨[], .nil, by simpa using ok⟩
    | cons c cs =>
      rw [scan] at ok
      split at ok
      · obtain ⟨ts, h, eq⟩ := ih ok
        exact ⟨ts, .space ‹_› h, eq⟩
      · rename_i ns
        split at ok <;> try contradiction
        rename_i t rest found
        obtain ⟨ts, h, eq⟩ := ih ok
        exact ⟨t :: ts, .token (Bool.eq_false_iff.mpr ns) (nextToken_iff.mp found) h,
          by simpa using eq⟩

private theorem Lex.scan_complete {cs ts} (h : Lex cs ts) (n : Nat) (acc : Tokens)
    (enough : cs.length ≤ n) : scan n cs acc = some (acc.reverse ++ ts) := by
  induction h generalizing n acc with
  | nil => simp [scan]
  | space sp _ ih =>
    cases n with
    | zero => simp at enough
    | succ n => simp [scan, sp, ih n acc (by simpa using enough)]
  | @token c cs t rest ts ns piece _ ih =>
    cases n with
    | zero => simp at enough
    | succ n =>
      obtain ⟨w, rfl⟩ := piece.suffix
      have le : rest.length ≤ n := by simp only [List.length_cons, List.length_append] at enough; omega
      simp [scan, ns, nextToken_iff.mpr piece, ih n (t :: acc) le]

theorem lex_iff {cs ts} : lex cs = some ts ↔ Lex cs ts := by
  constructor
  · intro ok
    obtain ⟨_, h, rfl⟩ := scan_sound ok
    exact h
  · intro h
    exact h.scan_complete cs.length [] (Nat.le_refl _)

end FormLang.Stage2.LogicSource
