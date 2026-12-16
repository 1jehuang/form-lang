import FormLang.Stage2.LogicSourceLex

/-!
Numeric tests in `bootstrap/logic_source.form`, independently of addresses.
Ordinary token spellings are never truncated. Only the keyword test uses a
base-128 accumulator, which stops growing after nine bytes. The special tenth
byte of `generalize` and the disjoint numeral range are checked separately.
-/
namespace FormLang.Stage2.LogicSource

private theorem snoc_induction {motive : Bytes → Prop} (nil : motive [])
    (step : ∀ xs x, motive xs → motive (xs ++ [x])) (xs : Bytes) : motive xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact nil
  | cons x ys ih => rw [List.reverse_cons]; exact step _ _ ih

private theorem radix_bound (base : Nat) (value : Nat → Nat) {xs : Bytes}
    (bound : ∀ x ∈ xs, value x < base) :
    xs.foldl (fun n x => base * n + value x) 0 < base ^ xs.length := by
  induction xs using snoc_induction with
  | nil => simp
  | step xs x ih =>
    have tail := bound x (by simp)
    have head := Nat.mul_le_mul_left base (ih fun y hy => bound y (List.mem_append_left _ hy))
    rw [Nat.mul_succ] at head
    rw [List.foldl_append, List.length_append, List.length_singleton, Nat.pow_succ,
      Nat.mul_comm (base ^ _)]
    simp only [List.foldl_cons, List.foldl_nil]
    omega

/-- The nine-byte key before the special-case dispatch. -/
def base128 (w : Bytes) : Nat := w.foldl (fun n c => 128 * n + c) 0

private theorem base128_snoc (w : Bytes) (c : Nat) : base128 (w ++ [c]) = 128 * base128 w + c := by
  simp [base128]

private theorem base128_injective {a b : Bytes} (ha : ∀ c ∈ a, 48 ≤ c ∧ c < 128)
    (hb : ∀ c ∈ b, 48 ≤ c ∧ c < 128) (eq : base128 a = base128 b) : a = b := by
  induction a using snoc_induction generalizing b with
  | nil =>
    induction b using snoc_induction with
    | nil => rfl
    | step b d _ =>
      have := hb d (by simp)
      rw [base128_snoc, show base128 [] = 0 by rfl] at eq
      omega
  | step a c ih =>
    have hc := ha c (by simp)
    rw [base128_snoc] at eq
    induction b using snoc_induction with
    | nil => rw [show base128 [] = 0 by rfl] at eq; omega
    | step b d _ =>
      have hd := hb d (by simp)
      rw [base128_snoc] at eq
      have h := ih (fun i hi => ha i (List.mem_append_left _ hi))
        (fun i hi => hb i (List.mem_append_left _ hi)) (by omega)
      rw [h, show c = d by omega]

theorem key_fits {w : Bytes} (valid : Identifier w) : base128 (w.take 9) < 2 ^ 63 := by
  have h := radix_bound 128 id (xs := w.take 9)
    (fun c hc => (valid.bounds c (List.mem_of_mem_take hc)).2)
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (List.length_take_le 9 w))

def keywordKey (w : Bytes) : Nat :=
  if w.length ≤ 9 then base128 w
  else if w.length = 10 ∧ base128 (w.take 9) = 7479277417458775290 ∧ w[9]? = some 101 then 1
  else 0

/-- All keys actually compared in the guest's statement and script passes. -/
inductive Keyword : Bytes → Nat → Prop where
  | all : Keyword (ascii "forall") 3534730327660
  | holds : Keyword (ascii "Holds") 19561919091
  | induction : Keyword (ascii "induction") 7628415720419391470
  | intro : Keyword (ascii "intro") 28418324847
  | split : Keyword (ascii "split") 31106741492
  | exact : Keyword (ascii "exact") 27365241332
  | apply : Keyword (ascii "apply") 26274969209
  | cases : Keyword (ascii "cases") 26780431091
  | mp : Keyword (ascii "mp") 14064
  | generalize : Keyword (ascii "generalize") 1
  | atIndex : Keyword (ascii "at") 12532

private theorem short_key {w k n} (valid : Identifier w) (ok : ∀ c ∈ k, 48 ≤ c ∧ c < 128)
    (short : k.length ≤ 9) (key : base128 k = n) (large : 1 < n) : keywordKey w = n ↔ w = k := by
  constructor
  · intro eq
    unfold keywordKey at eq
    split at eq
    · exact base128_injective valid.bounds ok (eq.trans key.symm)
    · split at eq <;> omega
  · rintro rfl
    rw [keywordKey, ite_eq_left short, key]

private theorem generalize_key {w} (valid : Identifier w) : keywordKey w = 1 ↔ w = ascii "generalize" := by
  constructor
  · intro eq
    unfold keywordKey at eq
    split at eq
    · have bounds := valid.bounds
      clear valid
      induction w using snoc_induction with
      | nil => contradiction
      | step w c _ =>
        have := bounds c (by simp)
        rw [base128_snoc] at eq
        omega
    · split at eq <;> try contradiction
      rename_i h
      obtain ⟨size, key, last⟩ := h
      have first : w.take 9 = ascii "generaliz" :=
        base128_injective (fun c hc => valid.bounds c (List.mem_of_mem_take hc)) (by decide) key
      have lt : 9 < w.length := by omega
      rw [List.getElem?_eq_getElem lt] at last
      have full := List.take_succ_eq_append_getElem lt
      rw [List.take_of_length_le (by omega), first, Option.some.inj last] at full
      exact full
  · rintro rfl
    rfl

/-- For every valid identifier, the guest constant comparison is equivalent
to an exact keyword spelling test. Non-keyword names need not have distinct keys. -/
theorem keywordKey_iff {w k n} (valid : Identifier w) (keyword : Keyword k n) :
    keywordKey w = n ↔ w = k := by
  cases keyword with
  | generalize => exact generalize_key valid
  | _ => apply short_key valid <;> decide

theorem Lex.keyword {cs ts w k n} (h : Lex cs ts) (mem : .name w ∈ ts) (keyword : Keyword k n) :
    keywordKey w = n ↔ w = k := keywordKey_iff (h.spelling mem).1 keyword

private theorem decimal_bound {ds} (digits : ∀ d ∈ ds, digit d = true) (size : ds.length ≤ 5) :
    decimal ds < 100000 := by
  have h := radix_bound 10 (fun c => c - 48) (xs := ds) fun c hc => by
    have := digits c hc
    simp [digit] at this
    omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) size)

/-- No successful decimal can be confused with punctuation or a trie node. -/
theorem Lex.number {cs ts n} (h : Lex cs ts) (mem : .number n ∈ ts) :
    n < 100000 ∧ 128 ≤ n + 128 ∧ n + 128 < 3000000 := by
  induction h with
  | nil => contradiction
  | space _ _ ih => exact ih mem
  | token _ piece _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · cases piece with
      | number first run size _ =>
        have h := decimal_bound (ds := _ :: _) (by simpa using And.intro first run.all) size
        omega
      | mark found => unfold punctuation at found; split at found <;> cases found
    · exact ih later

/-- Neither the separating LF nor the final NUL is part of either slice. -/
def Stripped (cs : Bytes) : Prop := ∀ c ∈ cs, 9 ≤ c ∧ c < 128 ∧ c ≠ 10

private theorem Piece.stripped {c cs t rest} (h : Piece c cs t rest) (tail : Stripped rest) :
    Stripped (c :: cs) := by
  intro d hd
  cases h with
  | name first run =>
    rw [← List.cons_append, List.mem_append] at hd
    rcases hd with inside | after
    · have name : Identifier (_ :: _) := ⟨_, _, rfl, first, run.all⟩
      have := name.bounds d inside
      omega
    · exact tail d after
  | number first run _ _ =>
    simp only [List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | inside | after
    · simp [digit] at first; omega
    · have := run.all d inside
      simp [digit] at this
      omega
    · exact tail d after
  | arrow =>
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | after
    · decide
    · decide
    · exact tail d after
  | mark found =>
    rcases List.mem_cons.mp hd with rfl | after
    · unfold punctuation at found
      split at found <;> cases found <;> decide
    · exact tail d after

theorem Lex.stripped {cs ts} (h : Lex cs ts) : Stripped cs := by
  induction h with
  | nil => intro _ mem; contradiction
  | space sp _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | after
    · simp [LogicSource.space] at sp; omega
    · exact ih d after
  | token _ piece _ ih => exact piece.stripped ih

end FormLang.Stage2.LogicSource
