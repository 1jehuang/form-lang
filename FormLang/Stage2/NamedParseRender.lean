import FormLang.Stage2.NamedParseProgram

/-!
# Byte witnesses for the whole named fragment

The grammar is inhabited for arbitrary declarations and resolved programs.
These lemmas produce a concrete spelling, not just a token inverse. In the
other direction `parse_iff` handles *all* spellings, including leading
zeros, comments, omitted final LF and adjacency without spaces.
-/
namespace FormLang.Stage2.NamedParse

private def numeral (v : Nat) := (Nat.toDigits 10 v).map Char.toNat

private theorem numeral_word {v : Nat} (small : v < 2^64) : Decimal (numeral v) v := by
  refine ⟨by simp [numeral, Nat.toDigits_ne_nil], ?_, ?_, small, ?_⟩
  · rw [numeral, List.length_map, Nat.length_toDigits_le_iff (by decide) (by decide)]
    omega
  · intro c h
    obtain ⟨ch, mem, rfl⟩ := List.mem_map.mp h
    exact Char.isDigit_iff_toNat.mp (Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem)
  · rw [numeral, List.foldl_map]
    simpa only [Nat.ofDigitChars_eq_foldl, Nat.mul_comm 10, Char.reduceToNat] using
      (Nat.ofDigitChars_ten_toDigits (n := v)).symm

private def printable : Token → Prop
  | .name x => Identifier x
  | .lit v => v < 2^64
  | .sym c => Symbol c ∧ c ≤ 127
  | .eol => True

private def spelling : Token → Bytes
  | .name x => x ++ [32]
  | .lit v => numeral v ++ [32]
  | .sym c => [c, 32]
  | .eol => [10]

private def ascii (cs : Bytes) := ∀ c ∈ cs, 0 < c ∧ c ≤ 127

private theorem print_one (t : Token) (ok : printable t) {xs ts} (tail : Scans xs ts) :
    Scans (spelling t ++ xs) (t :: ts) ∧ ascii (spelling t) := by
  have gap := Scans.space (c := 32) (.inl rfl) tail
  cases t with
  | name x =>
    change Identifier x at ok
    cases x with
    | nil => contradiction
    | cons c cs =>
      rw [spelling, List.append_assoc, List.singleton_append, List.cons_append]
      refine ⟨.name ok (by simp [Stops, Part, Initial, Digit]) gap, ?_⟩
      rw [ascii, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_singleton]
      obtain ⟨start, body⟩ := ok
      refine ⟨⟨by unfold Initial at start; omega, ?_⟩, by decide⟩
      intro b hb
      have := body b hb
      unfold Part Initial Digit at this; omega
  | lit v =>
    have word := numeral_word (v := v) ok
    rw [spelling, List.append_assoc, List.singleton_append]
    cases eq : numeral v with
    | nil => exact (word.1 eq).elim
    | cons c cs =>
      rw [eq] at word
      rw [List.cons_append]
      refine ⟨.lit word (by simp [Stops, Digit]) gap, ?_⟩
      rw [ascii, List.forall_mem_append, List.forall_mem_singleton]
      refine ⟨?_, by decide⟩
      intro b hb
      have := word.2.2.1 b hb
      unfold Digit at this; omega
  | sym c =>
    obtain ⟨sym, small⟩ := ok
    refine ⟨.sym sym gap, ?_⟩
    have := sym.1
    simp [ascii, spelling]; omega
  | eol => exact ⟨.line (.inl rfl) tail, by simp [ascii, spelling]⟩

private theorem print_all (ts : Row) (ok : ∀ t ∈ ts, printable t) :
    Scans (ts.flatMap spelling) ts ∧ ascii (ts.flatMap spelling) := by
  induction ts with
  | nil => exact ⟨.done, by simp [ascii]⟩
  | cons t ts ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨tail, bytes⟩ := ih rest
    obtain ⟨scan, head⟩ := print_one t h tail
    exact ⟨scan, List.forall_mem_append.mpr ⟨head, bytes⟩⟩

private def padded (rs : List Row) := rs.flatMap fun r => r ++ [.eol]

private def Good (ts : Row) := ts ≠ [] ∧ ∀ t ∈ ts, t ≠ .eol ∧ printable t

private theorem padded_rows (rs : List Row) (good : ∀ r ∈ rs, Good r) :
    rows (padded rs) = rs ∧ ∀ t ∈ padded rs, printable t := by
  induction rs with
  | nil => simp [rows, padded]
  | cons r rs ih =>
    obtain ⟨⟨ne, valid⟩, rest⟩ := List.forall_mem_cons.mp good
    obtain ⟨eq, tail⟩ := ih rest
    have stop : Token.eol ∉ r := fun h => (valid _ h).1 rfl
    change rows ((r ++ [.eol]) ++ padded rs) = _ ∧ ∀ t ∈ (r ++ [.eol]) ++ padded rs, _
    rw [List.append_assoc, List.singleton_append, List.forall_mem_append, List.forall_mem_cons]
    refine ⟨?_, fun t h => (valid t h).2, trivial, tail⟩
    rw [rows, List.splitOn_append_cons_self_of_not_mem stop, List.filter_cons_of_pos (by simpa)]
    exact congrArg (r :: ·) eq

private theorem forms_good (p : Program) (ids : ∀ x ∈ p.names, Identifier x) :
    ∀ r ∈ p.forms, Good r := by
  rw [Program.forms, List.forall_mem_cons]
  constructor
  · refine ⟨by simp [header], ?_⟩
    rw [header, List.forall_mem_cons]
    refine ⟨⟨by simp, (identifier_iff registers).mp (by decide)⟩, ?_⟩
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact ⟨by simp, ids _ hx⟩
  · intro r hr
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simp [statement], ?_⟩
    intro t ht
    rcases statement_tokens _ _ _ ht with rfl | good
    · exact ⟨by simp, by simp [printable, Symbol, Part, Initial, Digit]⟩
    cases t with
    | eol => contradiction
    | name x => exact ⟨by simp, ids _ good⟩
    | lit v => exact ⟨by simp, good⟩
    | sym c =>
      rcases good with rfl | rfl | rfl | rfl <;>
        simp [printable, Symbol, Part, Initial, Digit]

/-- Space-delimited tokens and LF after every row. -/
def Program.text (p : Program) : Bytes := (padded p.forms).flatMap spelling

/-- Even duplicate, reserved and over-capacity identifier lists have an
exact tokenization. Rejection happens in the declaration pass. -/
theorem Program.spells_text (p : Program) (ids : ∀ x ∈ p.names, Identifier x) :
    Spells p.text p.forms := by
  obtain ⟨eq, good⟩ := padded_rows _ (forms_good p ids)
  exact ⟨_, (print_all _ good).1, eq⟩

/-- Construct an entire byte-level input for any well-formed program whose
spelling fits. No lexical, declaration or resolution success is assumed. -/
theorem parse_text {p : Program} (ok : p.Valid) (fit : p.text.length ≤ 131072) :
    parse p.text = some p := by
  have ids : ∀ x ∈ p.names, Identifier x := fun x h => (ok.1.2.2.2 x h).1
  obtain ⟨eq, good⟩ := padded_rows _ (forms_good p ids)
  obtain ⟨scan, bytes⟩ := print_all _ good
  apply (parse_iff _ _).mpr
  refine ⟨⟨?_, fit, bytes⟩, ok, _, scan, eq⟩
  change 0 < (114 :: _).length
  exact Nat.succ_pos _

end FormLang.Stage2.NamedParse
