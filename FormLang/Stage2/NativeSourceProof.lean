import FormLang.Stage2.NativeBootstrap
import FormLang.Stage2.Resource

/-! Roundtrip and source admission for the actual printed native bootstrap.
Check only the statement shape and numerical bounds by computation. Strings,
decimal conversion, lexing and parsing are handled compositionally. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Front

private def fits (n : Nat) := decide (n < 2^64)
private def width (n : Nat) := if n < 1000 then 4 else 21

private def args : Basic → List Nat
  | .li d n => [d,n]
  | .add d a b | .sub d a b => [d,a,b]
  | .ld d a | .st d a => [d,a]
  | _ => []

private def supported : Basic → Bool
  | .ldw .. | .stw .. => false
  | _ => true

private def check : Stmt → Bool
  | .basic b => supported b && (args b).all fits
  | .asm d => (d.length :: assemble d).all fits
  | .seq a b => check a && check b
  | .ifz r a b => fits r && check a && check b
  | .whilenz r a => fits r && check a

private def bound : Stmt → Nat
  | .basic b => 2 + ((args b).map width).sum
  | .asm d => 2 + ((d.length :: assemble d).map width).sum
  | .seq a b => 2 + bound a + bound b
  | .ifz r a b => 2 + width r + bound a + bound b
  | .whilenz r a => 2 + width r + bound a

private def codes (s : String) := s.toList.map Char.toNat

private theorem codes_append (s t : String) : codes (s ++ t) = codes s ++ codes t := by
  simp [codes]

private theorem decimal (n : Nat) (tail : List Nat) :
    lex (codes (toString n) ++ tail) = lexGo tail (some n) := by
  simp only [codes, Nat.toString_eq_repr, Nat.toList_repr, lex]
  induction n using Nat.strongRecOn generalizing tail with
  | ind n ih =>
    by_cases h : n < 10
    · rw [Nat.toDigits_of_lt_base h, List.map_singleton, Nat.toNat_digitChar_of_lt_ten h,
        List.singleton_append, lexGo]
      have hd : isDigit (48+n) = true := by simp [isDigit]; omega
      simp [hd]
    · rw [Nat.toDigits_of_base_le (by decide) (Nat.le_of_not_gt h), List.map_append,
        List.append_assoc, ih (n / 10) (by omega), List.map_singleton,
        Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide)),
        List.singleton_append, lexGo]
      have hd : isDigit (48+n%10) = true := by simp [isDigit]; omega
      simp only [hd, ↓reduceIte, Option.getD_some, Nat.add_sub_cancel_left]
      rw [show n / 10 * 10 + n % 10 = n by omega]

private theorem decimal_nz (n : Nat) : 0 ∉ codes (toString n) := by
  simp only [codes, Nat.toString_eq_repr, Nat.toList_repr, List.mem_map]
  rintro ⟨c, hc, e⟩
  have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  rw [← Char.ofNat_toNat c, e] at h
  contradiction

private theorem decimal_length (n : Nat) (hn : fits n) :
    (codes (toString n)).length + 1 ≤ width n := by
  simp only [codes, List.length_map, Nat.toString_eq_repr, Nat.toList_repr]
  unfold width
  split
  · exact Nat.succ_le_succ ((Nat.length_toDigits_le_iff (by decide) (by decide)).2 (by assumption))
  · apply Nat.succ_le_succ
    apply (Nat.length_toDigits_le_iff (by decide) (by decide)).2
    exact Nat.lt_trans (of_decide_eq_true hn) (by decide)

private def fitTok : Tok → Bool
  | .kw _ => true
  | .num n => fits n

private structure Emits (s : String) (ts : List Tok) (lim : Nat) : Prop where
  tokens : ∀ tail, lex (codes s ++ tail) = ts ++ lex tail
  nonzero : 0 ∉ codes s
  small : (codes s).length ≤ lim
  words : ts.all fitTok

private theorem Emits.append {a b ts us m n} (ha : Emits a ts m) (hb : Emits b us n) :
    Emits (a ++ b) (ts ++ us) (m+n) where
  tokens tail := by rw [codes_append, List.append_assoc, ha.tokens, hb.tokens, List.append_assoc]
  nonzero := by simp [codes_append, ha.nonzero, hb.nonzero]
  small := by rw [codes_append, List.length_append]; exact Nat.add_le_add ha.small hb.small
  words := by rw [List.all_append, ha.words, hb.words]; rfl

private theorem numeral {n} (h : fits n) {sep : String} (hs : sep = " " ∨ sep = "\n") :
    Emits (toString n ++ sep) [.num n] (width n) where
  tokens tail := by
    rw [codes_append, List.append_assoc, decimal]
    rcases hs with rfl | rfl <;> rfl
  nonzero := by
    rw [codes_append, List.mem_append, not_or]
    exact ⟨decimal_nz n, by rcases hs with rfl | rfl <;> decide⟩
  small := by
    rw [codes_append, List.length_append]
    rcases hs with rfl | rfl <;> exact decimal_length _ h
  words := by simp [fitTok,h]

private theorem nums_text {ns : List Nat} (hn : ns.all fits) (ne : ns ≠ []) :
    Emits (wordsText ns ++ "\n") (ns.map Tok.num) (ns.map width).sum := by
  induction ns with
  | nil => contradiction
  | cons n ns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hn
    cases ns with
    | nil => simpa [wordsText] using numeral hn.1 (Or.inr rfl)
    | cons m ms =>
      simpa [wordsText, String.intercalate_cons_cons, String.append_assoc] using
        (numeral hn.1 (Or.inl rfl)).append (ih hn.2 (by simp))

private def letter : Kw → String
  | .S => "S" | .I => "I" | .W => "W" | .A => "A" | .L => "L"
  | .P => "P" | .M => "M" | .R => "R" | .T => "T" | .F => "F"

private theorem keyword (k : Kw) {sep : String} (hs : sep = " " ∨ sep = "\n") :
    Emits (letter k ++ sep) [.kw k] 2 := by
  have hc : codes (letter k ++ sep) = [k.code, 32] ∨ codes (letter k ++ sep) = [k.code, 10] := by
    rcases hs with rfl | rfl <;> cases k <;> decide
  constructor
  · intro tail
    rcases hc with h | h <;> rw [h] <;> cases k <;> rfl
  · rcases hc with h | h <;> rw [h] <;> cases k <;> decide
  · rcases hc with h | h <;> rw [h] <;> exact Nat.le_refl _
  · rfl

private def row (k : Kw) (ns : List Nat) : String :=
  if ns.isEmpty then letter k else letter k ++ " " ++ wordsText ns

private theorem row_ok (k : Kw) {ns : List Nat} (hn : ns.all fits) :
    Emits (row k ns ++ "\n") (.kw k :: ns.map Tok.num) (2 + (ns.map width).sum) := by
  unfold row
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact keyword k (Or.inr rfl)
  · rename_i h
    rw [String.append_assoc]
    exact (keyword k (Or.inl rfl)).append (nums_text hn (by simpa using h))

private def opcode : Basic → Kw
  | .li .. => .L | .add .. => .P | .sub .. => .M | .ld .. => .R | .st .. => .T
  | _ => .F

private theorem basic_row {b} (h : supported b) : basicText b = row (opcode b) (args b) := by
  cases b <;> try contradiction
  all_goals simp [basicText, row, opcode, letter, args, wordsText, String.intercalate_cons_cons,
    String.append_assoc] <;> rfl

private theorem asm_row (d : List Instr) : toText (.asm d) = row .A (d.length :: assemble d) := by
  cases d with
  | nil => rfl
  | cons i d =>
    rw [toText] <;> try simp
    have ne : (assemble (i :: d)).map toString ≠ [] := by
      simp [← List.length_eq_zero_iff, assemble_length]
    simp [row, letter, wordsText, String.intercalate_cons_of_ne_nil ne, String.append_assoc]
    rfl

private def stream : Stmt → List Tok
  | .basic b => .kw (opcode b) :: (args b).map Tok.num
  | .asm d => .kw .A :: .num d.length :: (assemble d).map Tok.num
  | .seq a b => .kw .S :: (stream a ++ stream b)
  | .ifz r a b => .kw .I :: .num r :: (stream a ++ stream b)
  | .whilenz r a => .kw .W :: .num r :: stream a

private theorem string_id (s : String) : toString s = s := rfl

private theorem emits (s : Stmt) (h : check s) :
    Emits (toText s ++ "\n") (stream s) (bound s) := by
  induction s with
  | basic b =>
    simp only [check, Bool.and_eq_true] at h
    rw [toText, basic_row h.1]
    exact row_ok _ h.2
  | asm d =>
    rw [asm_row]
    exact row_ok _ h
  | seq a b ia ib =>
    simp only [check, Bool.and_eq_true] at h
    have head : Emits "S\n" [.kw .S] 2 := keyword .S (Or.inr rfl)
    simpa [string_id, toText, stream, bound, String.append_assoc] using
      (head.append (ia h.1)).append (ib h.2)
  | ifz r a b ia ib =>
    simp only [check, Bool.and_eq_true] at h
    have head : Emits (s!"I {r}" ++ "\n") [.kw .I, .num r] (2 + width r) := by
      simpa [string_id, row, letter, wordsText] using row_ok .I (ns := [r]) (by simp [h.1.1])
    simpa [string_id, toText, stream, bound, String.append_assoc] using
      (head.append (ia h.1.2)).append (ib h.2)
  | whilenz r a ia =>
    simp only [check, Bool.and_eq_true] at h
    have head : Emits (s!"W {r}" ++ "\n") [.kw .W, .num r] (2 + width r) := by
      simpa [string_id, row, letter, wordsText] using row_ok .W (ns := [r]) (by simp [h.1])
    simpa [string_id, toText, stream, bound, String.append_assoc] using head.append (ia h.2)

private theorem read_nums (ns : List Nat) (rest : List Tok) :
    nums ns.length (ns.map Tok.num ++ rest) = some (ns,rest) := by
  induction ns <;> simp [nums, *]

private theorem reads (s : Stmt) (h : check s) (rest : List Tok) (n : Nat)
    (fuel : (stream s).length ≤ n) : parseN n (stream s ++ rest) = some (s, rest) := by
  induction s generalizing rest n with
  | basic b =>
    cases n with
    | zero => simp [stream] at fuel
    | succ => cases b <;> first | rfl | contradiction
  | asm d =>
    cases n with
    | zero => simp [stream] at fuel
    | succ =>
      simp only [stream, List.cons_append, parseN, ← assemble_length, read_nums,
        decode_assemble, ↓reduceIte]
  | seq a b ia ib | ifz r a b ia ib =>
    simp only [check, Bool.and_eq_true] at h
    cases n with
    | zero => simp [stream] at fuel
    | succ n =>
      simp only [stream, List.length_cons, List.length_append] at fuel
      simp only [stream, List.cons_append, List.append_assoc, parseN]
      rw [ia (by first | exact h.1 | exact h.1.2) _ n (by omega)]
      simp [ib h.2 rest n (by omega)]
  | whilenz r a ia =>
    simp only [check, Bool.and_eq_true] at h
    cases n with
    | zero => simp [stream] at fuel
    | succ n =>
      simp only [stream, List.length_cons] at fuel
      simp [stream, parseN, ia h.2 rest n (by omega)]

private theorem roundtrip (s : Stmt) (h : check s) : parseString (toText s ++ "\n") = some s := by
  have ts : lex (codes (toText s ++ "\n")) = stream s := by
    simpa only [List.append_nil, show lex [] = [] by rfl] using (emits s h).tokens []
  have hp := reads s h [] _ (Nat.le_refl _)
  rw [List.append_nil] at hp
  change parse (codes _) = _
  unfold parse
  rw [ts, hp]

private theorem words_fit (s : Stmt) (h : check s) : Validated.WordsFit (codes (toText s ++ "\n")) := by
  have ts : lex (codes (toText s ++ "\n")) = stream s := by
    simpa only [List.append_nil, show lex [] = [] by rfl] using (emits s h).tokens []
  intro n hn
  rw [ts] at hn
  exact of_decide_eq_true (List.all_eq_true.mp (emits s h).words _ hn)

/- Only this fixed input needs computation. In particular the kernel does not
need to normalize the full printed string or run the parser over it. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem verified : check program = true ∧ bound program ≤ Resource.maxText := by
  decide +kernel

theorem source_parse : parseString source = some program := roundtrip program verified.1

theorem source_words : Validated.WordsFit (source.toList.map Char.toNat) := words_fit program verified.1

theorem source_nul_free : ∀ c ∈ source.toList.map Char.toNat, c ≠ 0 := by
  rintro c hc rfl
  exact (emits program verified.1).nonzero hc

theorem source_length : (source.toList.map Char.toNat).length ≤ Resource.maxText :=
  Nat.le_trans (emits program verified.1).small verified.2

end FormLang.Stage2.NativeBootstrap
