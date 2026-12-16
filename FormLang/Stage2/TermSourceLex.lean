import FormLang.Stage2.TermKernelRun

/-!
Byte lexer for one LF-delimited declaration of `bootstrap/parse.form`.
The enclosing reader splits on LF before scanning, so spaces before the LF
cannot leak into the next declaration. There is no implicit CR or NUL.
Identifiers denote their complete spellings, not hashes or trie addresses.
-/
namespace FormLang.Stage2.TermSource

open TermKernel

abbrev Bytes := List Nat

def ascii (s : String) : Bytes := s.toList.map Char.toNat

inductive Tag where
  | ident (name : Bytes)
  | sort (level : Nat)
  | reflect (which : Nat)
  | decl (kind : Kind)
  | binder (lambda : Bool)
  | byKw | termKw | lpar | rpar | comma | colon | assign | arrow | maps
  deriving DecidableEq, Repr

structure Token where
  tag : Tag
  spaced : Bool
  deriving DecidableEq, Repr

def initial (c : Nat) : Bool := decide (c = 95 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122)

def digit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)

def letter (c : Nat) : Bool := initial c || digit c

def space (c : Nat) : Bool := decide (c = 32 ∨ c = 9)

def keyword (w : Bytes) : Option Tag :=
  if w = ascii "def" then some (.decl .defn)
  else if w = ascii "theorem" then some (.decl .thm)
  else if w = ascii "by" then some .byKw
  else if w = ascii "term" then some .termKw
  else if w = ascii "forall" then some (.binder false)
  else if w = ascii "fun" then some (.binder true)
  else if w = ascii "Prop" then some (.sort 0)
  else none

/-- `Type` itself is level one. A nonempty numeric suffix is reserved even
when ill-formed, and therefore cannot fall through to identifier lookup. -/
def suffixValue (ds : Bytes) := ds.foldl (fun a c => a * 10 + (c - 48)) 0

def typeLevel (ds : Bytes) : Option Tag :=
  if ds = [] then some (.sort 1)
  else if ds.length ≤ 2 ∧ ds.head? ≠ some 48 then
    let n := suffixValue ds
    if n ≤ 30 then some (.sort (n+1)) else none
  else none

def reservedType (w : Bytes) : Bool := w.take 4 == ascii "Type" && (w.drop 4).all digit

def classify (w : Bytes) : Option Tag :=
  if reservedType w then typeLevel (w.drop 4)
  else some ((keyword w).getD (.ident w))

theorem classify_type (ds : Bytes) (numeric : ∀ c ∈ ds, digit c = true) :
    classify (ascii "Type" ++ ds) = typeLevel ds := by
  have num := List.all_eq_true.mpr numeric
  change classify ([84,121,112,101] ++ ds) = _
  simp [classify, reservedType, show ascii "Type" = [84,121,112,101] by rfl, num]

private theorem ite_some_iff {α : Type} {p : Prop} [Decidable p] {a b : Option α} {r : α} :
    (if p then a else b) = some r ↔ (p ∧ a = some r) ∨ (¬p ∧ b = some r) := by
  by_cases h : p <;> simp [h]

theorem classify_type_iff {ds : Bytes} {u : Nat} (numeric : ∀ c ∈ ds, digit c = true) :
    classify (ascii "Type" ++ ds) = some (.sort u) ↔
      (ds = [] ∧ u = 1) ∨ (ds ≠ [] ∧ ds.length ≤ 2 ∧ ds.head? ≠ some 48 ∧
        suffixValue ds ≤ 30 ∧ u = suffixValue ds + 1) := by
  rw [classify_type ds numeric]
  simp [typeLevel, ite_some_iff, and_assoc, eq_comm (a := u)]

theorem classify_no_reflect {w i} : classify w ≠ some (.reflect i) := by
  have noKey : keyword w ≠ some (.reflect i) := by simp [keyword, ite_some_iff]
  cases hk : keyword w <;> simp [classify, typeLevel, ite_some_iff, hk] at noKey ⊢
  exact fun _ => noKey

theorem classify_ident_iff {w n : Bytes} : classify w = some (.ident n) ↔
    reservedType w = false ∧ keyword w = none ∧ w = n := by
  have noKey : keyword w ≠ some (.ident n) := by simp [keyword, ite_some_iff]
  have noType : typeLevel (w.drop 4) ≠ some (.ident n) := by simp [typeLevel, ite_some_iff]
  cases hk : keyword w <;> simp [classify, ite_some_iff, noType, hk] at noKey ⊢
  exact fun _ => noKey

/-- The symbol after `@` is the entire maximal identifier-character run. -/
def reflection (w : Bytes) : Option Nat :=
  if w = ascii "image" then some 0
  else if w = ascii "source" then some 1
  else if w = ascii "payload" then some 2
  else none

theorem reflection_iff {w i} : reflection w = some i ↔
    (w = ascii "image" ∧ i = 0) ∨ (w = ascii "source" ∧ i = 1) ∨
      (w = ascii "payload" ∧ i = 2) := by
  unfold reflection
  constructor
  · intro h
    split at h
    · exact .inl ⟨by assumption, (Option.some.inj h).symm⟩
    split at h
    · exact .inr (.inl ⟨by assumption, (Option.some.inj h).symm⟩)
    split at h
    · exact .inr (.inr ⟨by assumption, (Option.some.inj h).symm⟩)
    contradiction
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> rfl

/-- Maximal run, possibly empty, ending immediately before `rest`. -/
structure Run (w rest : Bytes) : Prop where
  all : ∀ c ∈ w, letter c = true
  boundary : match rest.head? with | some c => letter c = false | none => True

private theorem run_scan (cs : Bytes) : Run (cs.takeWhile letter) (cs.dropWhile letter) := by
  refine ⟨List.all_eq_true.mp List.all_takeWhile, ?_⟩
  have h := List.head?_dropWhile_not letter cs
  generalize (cs.dropWhile letter).head? = hd at h ⊢
  cases hd <;> exact h

private theorem Run.scan {w rest : Bytes} (h : Run w rest) :
    (w ++ rest).takeWhile letter = w ∧ (w ++ rest).dropWhile letter = rest := by
  rw [List.takeWhile_append_of_pos h.all, List.dropWhile_append_of_pos h.all]
  have bound := h.boundary
  cases rest with
  | nil => simp
  | cons c cs =>
    change letter c = false at bound
    simp [bound]

/-- The multi-byte marks consume the second byte even without spacing. -/
def punctuation (c : Nat) (cs : Bytes) : Option (Tag × Bytes) :=
  if c = 40 then some (.lpar, cs)
  else if c = 41 then some (.rpar, cs)
  else if c = 44 then some (.comma, cs)
  else if c = 58 then
    if cs.head? = some 61 then some (.assign, cs.tail) else some (.colon, cs)
  else if c = 45 ∧ cs.head? = some 62 then some (.arrow, cs.tail)
  else if c = 61 ∧ cs.head? = some 62 then some (.maps, cs.tail)
  else none

inductive Piece : Nat → Bytes → Tag → Bytes → Prop where
  | word {c w rest t} : initial c = true → Run w rest → classify (c :: w) = some t →
      Piece c (w ++ rest) t rest
  | quote {w rest i} : Run w rest → reflection w = some i →
      Piece 64 (w ++ rest) (.reflect i) rest
  | mark {c cs t rest} : initial c = false → c ≠ 64 → punctuation c cs = some (t, rest) →
      Piece c cs t rest

def nextPiece (c : Nat) (cs : Bytes) : Option (Tag × Bytes) :=
  if initial c then (classify (c :: cs.takeWhile letter)).map (·, cs.dropWhile letter)
  else if c = 64 then (reflection (cs.takeWhile letter)).map fun i => (.reflect i, cs.dropWhile letter)
  else punctuation c cs

theorem nextPiece_iff {c cs t rest} : nextPiece c cs = some (t, rest) ↔ Piece c cs t rest := by
  unfold nextPiece
  constructor
  · intro h
    split at h
    · obtain ⟨_, tag, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      simpa only [List.takeWhile_append_dropWhile] using Piece.word ‹_› (run_scan cs) tag
    · rename_i neg
      split at h
      · subst c
        obtain ⟨_, tag, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        simpa only [List.takeWhile_append_dropWhile] using Piece.quote (run_scan cs) tag
      · exact .mark (Bool.eq_false_iff.mpr neg) ‹_› h
  · intro h
    cases h with
    | word start run tag => simp [start, run.scan.1, run.scan.2, tag]
    | quote run tag => simp [show initial 64 = false by rfl, run.scan.1, run.scan.2, tag]
    | mark neg ne ok => simp [neg, ne, ok]

theorem Piece.suffix {c cs t rest} (h : Piece c cs t rest) : ∃ pre, cs = pre ++ rest := by
  cases h with
  | word | quote => exact ⟨_, rfl⟩
  | mark _ _ hp =>
    simp [punctuation, ite_some_iff] at hp
    have : rest = cs ∨ rest = cs.tail := by grind
    rcases this with rfl | rfl
    · exact ⟨[], rfl⟩
    · cases cs with
      | nil => exact ⟨[], rfl⟩
      | cons c _ => exact ⟨[c], rfl⟩

theorem Piece.length_le {c cs t rest} (h : Piece c cs t rest) : rest.length ≤ cs.length := by
  obtain ⟨_, rfl⟩ := h.suffix
  simp

theorem Piece.reflect {c cs i rest} (h : Piece c cs (.reflect i) rest) :
    c = 64 ∧ ∃ w, cs = w ++ rest ∧ Run w rest ∧ reflection w = some i := by
  cases h with
  | quote run found => exact ⟨rfl, _, rfl, run, found⟩
  | word _ _ tag => exact (classify_no_reflect tag).elim
  | mark _ _ hp => simp [punctuation, ite_some_iff] at hp

theorem Piece.decl {c cs k rest} (h : Piece c cs (.decl k) rest) :
    ∃ w, cs = w ++ rest ∧ initial c = true ∧ Run w rest ∧ classify (c :: w) = some (.decl k) := by
  cases h with
  | word start run tag => exact ⟨_, rfl, start, run, tag⟩
  | mark _ _ hp => simp [punctuation, ite_some_iff] at hp

/-- Exact spelling, including the first byte and every continuation byte.
No keyword, out-of-range reserved sort, or prefix of a longer name qualifies. -/
theorem Piece.ident {c cs n rest} (h : Piece c cs (.ident n) rest) :
    ∃ w, n = c :: w ∧ cs = w ++ rest ∧ initial c = true ∧ Run w rest ∧
      reservedType n = false ∧ keyword n = none := by
  cases h with
  | word start run tag =>
    obtain ⟨ht, hk, rfl⟩ := classify_ident_iff.mp tag
    exact ⟨_, rfl, rfl, start, run, ht, hk⟩
  | mark _ _ hp =>
    simp [punctuation, ite_some_iff] at hp

/-- Position-sensitive tokenization. A space affects the next token only. -/
inductive Tokens : Bool → Bytes → List Token → Prop where
  | done {gap} : Tokens gap [] []
  | skip {gap c cs ts} : space c = true → Tokens true cs ts → Tokens gap (c :: cs) ts
  | emit {gap c cs t rest ts} : space c = false → Piece c cs t rest → Tokens false rest ts →
      Tokens gap (c :: cs) (⟨t, gap⟩ :: ts)

/-- The complete raw spelling of a particular identifier occurrence. -/
structure Spelled (line n : Bytes) : Prop where
  ordinary : reservedType n = false ∧ keyword n = none
  occurrence : ∃ pre c w rest, line = pre ++ n ++ rest ∧ n = c :: w ∧ initial c = true ∧ Run w rest

private theorem Spelled.prepend {line n} (s : Spelled line n) (p : Bytes) :
    Spelled (p ++ line) n := by
  obtain ⟨pre, c, w, rest, rfl, ok⟩ := s.occurrence
  exact ⟨s.ordinary, p ++ pre, c, w, rest, by simp, ok⟩

theorem Tokens.spelled {gap line ts n b} (h : Tokens gap line ts)
    (mem : ⟨.ident n, b⟩ ∈ ts) : Spelled line n := by
  induction h with
  | done => contradiction
  | @skip _ c _ _ _ _ ih => exact (ih mem).prepend [c]
  | @emit _ c cs _ rest _ _ piece _ ih =>
    rcases List.mem_cons.mp mem with first | later
    · cases first
      obtain ⟨w, eq, rfl, start, run, plain⟩ := piece.ident
      exact ⟨plain, [], c, w, rest, by simp [eq], eq, start, run⟩
    · obtain ⟨pre, rfl⟩ := piece.suffix
      exact (ih later).prepend (c :: pre)

private def scan : Nat → Bool → Bytes → List Token → Option (List Token)
  | _, _, [], acc => some acc.reverse
  | 0, _, _ :: _, _ => none
  | fuel+1, gap, c :: cs, acc =>
    if space c then scan fuel true cs acc
    else match nextPiece c cs with
    | none => none
    | some (t, rest) => scan fuel false rest (⟨t, gap⟩ :: acc)

def lex (line : Bytes) := scan line.length false line []

private theorem scan_sound {fuel gap cs acc out} (ok : scan fuel gap cs acc = some out) :
    ∃ ts, Tokens gap cs ts ∧ acc.reverse ++ ts = out := by
  induction fuel generalizing gap cs acc with
  | zero =>
    cases cs <;> rw [scan] at ok <;> try contradiction
    exact ⟨[], .done, by simpa using ok⟩
  | succ fuel ih =>
    cases cs with
    | nil => rw [scan] at ok; exact ⟨[], .done, by simpa using ok⟩
    | cons c cs =>
      rw [scan] at ok
      split at ok
      · obtain ⟨_, h, eq⟩ := ih ok
        exact ⟨_, .skip ‹_› h, eq⟩
      · rename_i neg
        split at ok <;> try contradiction
        obtain ⟨_, h, eq⟩ := ih ok
        exact ⟨_, .emit (Bool.eq_false_iff.mpr neg) (nextPiece_iff.mp ‹_›) h, by simpa using eq⟩

private theorem Tokens.scan_complete {gap cs ts} (h : Tokens gap cs ts) (acc : List Token)
    {fuel : Nat} (enough : cs.length ≤ fuel) : scan fuel gap cs acc = some (acc.reverse ++ ts) := by
  induction h generalizing fuel acc with
  | done => simp [scan]
  | skip sp _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => rw [scan, ite_eq_left sp]; exact ih acc (Nat.le_of_succ_le_succ enough)
  | emit sp piece _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have le := Nat.le_trans piece.length_le (Nat.le_of_succ_le_succ enough)
      simp [scan, sp, nextPiece_iff.mpr piece, ih _ le]

theorem lex_iff {line ts} : lex line = some ts ↔ Tokens false line ts := by
  constructor
  · intro ok
    obtain ⟨_, h, rfl⟩ := scan_sound ok
    exact h
  · intro h
    exact h.scan_complete [] (Nat.le_refl _)

end FormLang.Stage2.TermSource
