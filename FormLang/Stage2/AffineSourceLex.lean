import Init

/-! Byte and number layer of `bootstrap/affine_source.form`. Inputs are the
stripped payload bytes, *excluding* the transport NUL. The host rejects an
embedded NUL. The NUL at the end flushes the last pending word. This models
acceptance and the values produced, not the guest's diagnostic codes. -/
namespace FormLang.Stage2.AffineSource

abbrev Token := List Nat

-- LF and CR are not separators within a payload.
abbrev Space (c : Nat) : Prop := c = 32 ∨ c = 9 ∨ c = 11 ∨ c = 12
abbrev Mark (c : Nat) : Prop := c = 58 ∨ c = 61 ∨ c = 43

/-- The first and last token must touch the two ends of the payload. -/
structure Line (text : List Nat) : Prop where
  limit : text.length ≤ 131072
  first : ¬Space (text.headD 32)
  last : ¬Space (text.getLastD 32)
  ascii : ∀ c ∈ text, 0 < c ∧ c < 128

def lineOK (text : List Nat) : Bool :=
  decide (text.length ≤ 131072 ∧ ¬Space (text.headD 32) ∧ ¬Space (text.getLastD 32)) &&
    text.all (fun c => decide (0 < c ∧ c < 128))

theorem lineOK_iff (text : List Nat) : lineOK text = true ↔ Line text := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩⟩

/-- A (possibly empty) run between consecutive boundaries. -/
def Plain (w : Token) : Prop := ∀ c ∈ w, ¬Space c ∧ ¬Mark c

def piece (w : Token) : List Token := if w = [] then [] else [w]

/-- Exact factorization into maximal runs and their terminating separators.
Spaces disappear, punctuation contributes a singleton, and adjacent
nonseparators cannot be split into distinct words. -/
inductive Tokens : List Nat → List Token → Prop where
  | last {w} : Plain w → Tokens w (piece w)
  | space {w c cs ts} : Plain w → Space c → Tokens cs ts →
      Tokens (w ++ c :: cs) (piece w ++ ts)
  | mark {w c cs ts} : Plain w → Mark c → Tokens cs ts →
      Tokens (w ++ c :: cs) (piece w ++ [c] :: ts)

private theorem piece_le (w : Token) : (piece w).length ≤ w.length := by
  cases w <;> simp [piece]

/-- At most two scratch words per byte for the `[start,stop)` pairs. -/
theorem Tokens.length_le {text ts} (h : Tokens text ts) : ts.length ≤ text.length := by
  induction h with
  | last => exact piece_le _
  | @space w _ _ _ _ _ _ ih | @mark w _ _ _ _ _ _ ih =>
    have := piece_le w
    simp only [List.length_append, List.length_cons]
    omega

-- Both accumulators are in reverse order. This keeps the streaming scan
-- tail recursive even for an entire maximum-length run or sum.
private def flush (w : Token) (acc : List Token) : List Token :=
  if w = [] then acc else w.reverse :: acc

private def scan : List Nat → Token → List Token → List Token
  | [], w, acc => (flush w acc).reverse
  | c :: cs, w, acc =>
    if Space c then scan cs [] (flush w acc)
    else if Mark c then scan cs [] ([c] :: flush w acc)
    else scan cs (c :: w) acc

def tokenize (text : List Nat) := scan text [] []

private theorem reverse_flush (w : Token) (acc : List Token) :
    (flush w acc).reverse = acc.reverse ++ piece w.reverse := by
  by_cases h : w = [] <;> simp [flush, piece, h]

private theorem emptyPlain : Plain [] := by simp [Plain]

private theorem scan_sound (cs w : List Nat) (acc : List Token) (hw : Plain w.reverse) :
    ∃ ts, Tokens (w.reverse ++ cs) ts ∧ scan cs w acc = acc.reverse ++ ts := by
  induction cs generalizing w acc with
  | nil => exact ⟨_, by rw [List.append_nil]; exact .last hw, reverse_flush w acc⟩
  | cons c cs ih =>
    rw [scan]
    by_cases s : Space c
    · obtain ⟨ts, tok, eq⟩ := ih [] (flush w acc) emptyPlain
      exact ⟨_, .space hw s tok, by simp [s, eq, reverse_flush]⟩
    by_cases m : Mark c
    · obtain ⟨ts, tok, eq⟩ := ih [] ([c] :: flush w acc) emptyPlain
      exact ⟨_, .mark hw m tok, by simp [s, m, eq, reverse_flush]⟩
    have hw' : Plain (c :: w).reverse := by
      intro b hb
      rcases List.mem_cons.mp (List.mem_reverse.mp hb) with rfl | hb
      · exact ⟨s,m⟩
      · exact hw b (List.mem_reverse.mpr hb)
    obtain ⟨ts, tok, eq⟩ := ih (c :: w) acc hw'
    exact ⟨ts, by simpa using tok, by simp [s, m, eq]⟩

private theorem scan_plain {w : Token} (hw : Plain w) (cs rev acc) :
    scan (w ++ cs) rev acc = scan cs (w.reverse ++ rev) acc := by
  induction w generalizing rev with
  | nil => simp
  | cons c w ih =>
    have ⟨s,m⟩ := hw c (by simp)
    have rest : Plain w := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp [scan, s, m, ih rest]

private theorem scan_complete {text ts} (h : Tokens text ts) (acc) :
    scan text [] acc = acc.reverse ++ ts := by
  induction h generalizing acc with
  | @last w hw =>
    have step := scan_plain hw [] [] acc
    simpa [scan, reverse_flush] using step
  | space hw s _ ih => simp [scan_plain hw, scan, s, ih, reverse_flush]
  | @mark w c _ _ hw m _ ih =>
    have s : ¬Space c := by unfold Space Mark at *; omega
    simp [scan_plain hw, scan, s, m, ih, reverse_flush]

theorem tokenize_iff (text : List Nat) (ts : List Token) : tokenize text = ts ↔ Tokens text ts := by
  constructor
  · rintro rfl
    obtain ⟨_, tok, eq⟩ := scan_sound text [] [] emptyPlain
    rw [tokenize, eq]
    exact tok
  · intro h
    exact scan_complete h []

/-! Decimal values are specified by an unbounded base-ten fold. The reader
counts *all* bytes, including leading zeroes, and checks the quotient and
remainder of `UINT64_MAX` before each multiply, not after wrapping. -/

def decimalStep (v c : Nat) := 10 * v + (c - 48)

structure Number (width : Nat) (ds : Token) (n : Nat) : Prop where
  nonempty : ds ≠ []
  count : ds.length ≤ width
  digits : ∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57
  value : ds.foldl decimalStep 0 = n

abbrev Room (v c : Nat) : Prop := v < 1844674407370955161 ∨ v = 1844674407370955161 ∧ c ≤ 53

theorem room_iff {v c : Nat} (lo : 48 ≤ c) (hi : c ≤ 57) :
    Room v c ↔ decimalStep v c < 2^64 := by
  unfold Room decimalStep
  omega

private def accumulate (v c : Nat) :=
  let twice := v + v
  let quad := twice + twice
  quad + quad + twice + (c - 48)

private theorem accumulate_eq (v c) : accumulate v c = decimalStep v c := by
  dsimp only [accumulate, decimalStep]
  omega

/-- Every addition in the guest's shift-free multiply-add fits a word. -/
theorem accumulate_fits {v c : Nat} (lo : 48 ≤ c) (hi : c ≤ 57) (room : Room v c) :
    let twice := v + v
    let quad := twice + twice
    twice < 2^64 ∧ quad < 2^64 ∧ quad + quad < 2^64 ∧ quad + quad + twice < 2^64 ∧
      quad + quad + twice + (c - 48) < 2^64 := by
  have := (room_iff lo hi).mp room
  unfold decimalStep at this
  dsimp only
  omega

private def digits : Nat → Token → Nat → Option Nat
  | _, [], v => some v
  | 0, _ :: _, _ => none
  | width + 1, c :: cs, v =>
    if 48 ≤ c ∧ c ≤ 57 ∧ Room v c then digits width cs (accumulate v c) else none

private theorem fold_le (cs : Token) (v) : v ≤ cs.foldl decimalStep v := by
  induction cs generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    exact Nat.le_trans (by unfold decimalStep; omega) (ih (decimalStep v c))

private theorem digits_iff (width : Nat) (cs : Token) (v n : Nat) (hv : v < 2^64) :
    digits width cs v = some n ↔ cs.length ≤ width ∧ (∀ c ∈ cs, 48 ≤ c ∧ c ≤ 57) ∧
      cs.foldl decimalStep v = n ∧ n < 2^64 := by
  induction cs generalizing width v with
  | nil => simp [digits]; exact fun e => e ▸ hv
  | cons c cs ih =>
    cases width with
    | zero => simp [digits]
    | succ k =>
      rw [digits, accumulate_eq, List.foldl_cons, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · intro h
        split at h <;> try contradiction
        rename_i ok
        obtain ⟨count, tail, value, bound⟩ :=
          (ih k _ ((room_iff ok.1 ok.2.1).mp ok.2.2)).mp h
        exact ⟨count, List.forall_mem_cons.mpr ⟨⟨ok.1, ok.2.1⟩, tail⟩, value, bound⟩
      · rintro ⟨count, all, value, bound⟩
        obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp all
        have small := Nat.lt_of_le_of_lt (fold_le cs (decimalStep v c)) (value.symm ▸ bound)
        rw [ite_eq_left ⟨lo,hi,(room_iff lo hi).mpr small⟩]
        exact (ih k _ small).mpr ⟨count,tail,value,bound⟩

def number (width : Nat) (ds : Token) : Option Nat :=
  if ds = [] then none else digits width ds 0

theorem number_iff (width : Nat) (ds : Token) (n : Nat) :
    number width ds = some n ↔ Number width ds n ∧ n < 2^64 := by
  unfold number
  split
  · exact ⟨by intro h; contradiction, fun h => (h.1.nonempty (by assumption)).elim⟩
  · rw [digits_iff _ _ _ _ (by decide)]
    exact ⟨fun ⟨l,d,v,b⟩ => ⟨⟨by assumption,l,d,v⟩,b⟩,
      fun ⟨⟨_,l,d,v⟩,b⟩ => ⟨l,d,v,b⟩⟩

end FormLang.Stage2.AffineSource
