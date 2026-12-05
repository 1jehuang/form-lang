import FormLang.SelfHost

/-!
# Front end, part 1: text syntax for `Stmt` and the Lean reference parser

Concrete syntax is prefix (Polish) notation: one keyword character per
constructor, decimal numerals, and anything else is whitespace. Prefix notation
needs no stack, so the machine front end (`FormLang.Front.Machine`) is a single
streaming loop.

| text              | `Stmt`                         |
|-------------------|--------------------------------|
| `S a b`           | `seq a b`                      |
| `I r a b`         | `ifz r a b`                    |
| `W r a`           | `whilenz r a`                  |
| `A n w1 .. w4n`   | `asm D` with `assemble D = ws` |
| `L d n`           | `li d n`                       |
| `P d a b`         | `add d a b`                    |
| `M d a b`         | `sub d a b`                    |
| `R d a`           | `ld d a`                       |
| `T a v`           | `st a v`                       |
| `F`               | `fence`                        |

Reference: `lex` then `parseN`, packaged as `parse`.

The key fact here is `fin_lex_parse`: the token transducer (`tokStep`,
`charStep`), which is what the machine runs, produces exactly `ser s` whenever
the reference parser accepts the text as `s`.
-/

set_option linter.deprecated false

namespace FormLang.Front
open Isa SelfHost

inductive Kw | S | I | W | A | L | P | M | R | T | F
deriving DecidableEq, Repr

def Kw.code : Kw → Nat
  | .S => 83 | .I => 73 | .W => 87 | .A => 65 | .L => 76
  | .P => 80 | .M => 77 | .R => 82 | .T => 84 | .F => 70

def allKw : List Kw := [.S, .I, .W, .A, .L, .P, .M, .R, .T, .F]

def kwOf (c : Nat) : Option Kw := allKw.find? (·.code = c)

inductive Tok | kw (k : Kw) | num (n : Nat)
deriving DecidableEq, Repr

def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-! ## Reference lexer and parser -/

def lexGo : List Nat → Option Nat → List Tok
  | [], none => []
  | [], some v => [.num v]
  | c :: cs, acc =>
    if isDigit c then lexGo cs (some (acc.getD 0 * 10 + (c - 48)))
    else (match acc with | some v => [.num v] | none => []) ++
      ((match kwOf c with | some k => [.kw k] | none => []) ++ lexGo cs none)

def lex (cs : List Nat) : List Tok := lexGo cs none

/-- Read `k` numerals. -/
def nums : Nat → List Tok → Option (List Nat × List Tok)
  | 0, ts => some ([], ts)
  | k + 1, .num v :: ts => (nums k ts).map fun (vs, r) => (v :: vs, r)
  | _ + 1, _ => none

def parseN : Nat → List Tok → Option (Stmt × List Tok)
  | 0, _ => none
  | n + 1, .kw .S :: ts =>
    match parseN n ts with
    | some (a, ts) => (parseN n ts).map fun (b, ts) => (.seq a b, ts)
    | none => none
  | n + 1, .kw .I :: .num r :: ts =>
    match parseN n ts with
    | some (a, ts) => (parseN n ts).map fun (b, ts) => (.ifz r a b, ts)
    | none => none
  | n + 1, .kw .W :: .num r :: ts => (parseN n ts).map fun (a, ts) => (.whilenz r a, ts)
  | _ + 1, .kw .A :: .num k :: ts =>
    match nums (4 * k) ts with
    | some (ws, ts) =>
      match decodeAll ws with
      | some D => if assemble D = ws then some (.asm D, ts) else none
      | none => none
    | none => none
  | _ + 1, .kw .L :: .num d :: .num v :: ts => some (.basic (.li d v), ts)
  | _ + 1, .kw .P :: .num d :: .num a :: .num b :: ts => some (.basic (.add d a b), ts)
  | _ + 1, .kw .M :: .num d :: .num a :: .num b :: ts => some (.basic (.sub d a b), ts)
  | _ + 1, .kw .R :: .num d :: .num a :: ts => some (.basic (.ld d a), ts)
  | _ + 1, .kw .T :: .num a :: .num v :: ts => some (.basic (.st a v), ts)
  | _ + 1, .kw .F :: ts => some (.basic .fence, ts)
  | _ + 1, _ => none

/-- **The reference parser.** Text (as character codes) to a program; all
tokens must be consumed. -/
def parse (cs : List Nat) : Option Stmt :=
  match parseN (lex cs).length (lex cs) with
  | some (s, []) => some s
  | _ => none

def parseString (t : String) : Option Stmt := parse (t.toList.map Char.toNat)

/-! ## The token transducer (what the machine runs) -/

structure X where
  K : Nat
  Z : Nat
  out : List Nat

def Kw.tmpl : Kw → List Nat
  | .S => [1] | .I => [2] | .W => [3] | .A => [4]
  | .L => [0, 0] | .P => [0, 1] | .M => [0, 2] | .R => [0, 3] | .T => [0, 4]
  | .F => [0, 5, 0, 0, 0]

/-- Operands still to read for a basic instruction. -/
def Kw.k : Kw → Nat
  | .L | .R | .T => 2 | .P | .M => 3 | _ => 0

/-- Trailing padding word after the operands. -/
def Kw.z : Kw → Nat
  | .L | .R | .T => 1 | _ => 0

def tokStep (x : X) : Tok → X
  | .kw k => ⟨k.k, k.z, x.out ++ k.tmpl⟩
  | .num v =>
    if x.K - 1 = 0 then ⟨0, 0, x.out ++ [v] ++ List.replicate x.Z 0⟩
    else ⟨x.K - 1, x.Z, x.out ++ [v]⟩

def tokRun (x : X) (ts : List Tok) : X := ts.foldl tokStep x

def charStep (c : Nat) (s : Option Nat × X) : Option Nat × X :=
  if isDigit c then (some (s.1.getD 0 * 10 + (c - 48)), s.2)
  else
    let x := match s.1 with | some v => tokStep s.2 (.num v) | none => s.2
    (none, match kwOf c with | some k => tokStep x (.kw k) | none => x)

/-- Run over the text, then flush with the terminator (character `0`). -/
def fin (cs : List Nat) (s : Option Nat × X) : X := (charStep 0 (cs.foldl (fun s c => charStep c s) s)).2

theorem kwOf_zero : kwOf 0 = none := by decide

theorem fin_lex (cs : List Nat) (acc : Option Nat) (x : X) :
    fin cs (acc, x) = tokRun x (lexGo cs acc) := by
  induction cs generalizing acc x with
  | nil =>
    cases acc <;> simp [fin, charStep, isDigit, kwOf_zero, lexGo, tokRun]
  | cons c cs ih =>
    have e : fin (c :: cs) (acc, x) = fin cs (charStep c (acc, x)) := rfl
    rw [e]
    by_cases hd : isDigit c
    · have : charStep c (acc, x) = (some (acc.getD 0 * 10 + (c - 48)), x) := by simp [charStep, hd]
      rw [this, ih]; simp [lexGo, hd]
    · cases acc <;> cases h : kwOf c <;>
        simp [charStep, hd, h, ih, lexGo, tokRun]

theorem nums_spec : ∀ (k : Nat) (ts : List Tok) (ws : List Nat) (r : List Tok),
    nums k ts = some (ws, r) → ts = ws.map Tok.num ++ r ∧ ws.length = k
  | 0, ts, ws, r, h => by simp [nums] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | k + 1, .num v :: ts, ws, r, h => by
    simp only [nums, Option.map_eq_some_iff] at h
    obtain ⟨⟨vs, r'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨h3, h4⟩ := nums_spec k ts vs _ h1
    subst h3; simp [h4]
  | _ + 1, .kw _ :: _, _, _, h => by simp [nums] at h
  | _ + 1, [], _, _, h => by simp [nums] at h

theorem tokRun_nums (ws : List Nat) (out : List Nat) (r : List Tok) :
    tokRun ⟨0, 0, out⟩ (ws.map Tok.num ++ r) = tokRun ⟨0, 0, out ++ ws⟩ r := by
  induction ws generalizing out with
  | nil => simp
  | cons w ws ih =>
    have := ih (out ++ [w])
    simp only [tokRun] at this ⊢
    show List.foldl tokStep (tokStep ⟨0, 0, out⟩ (.num w)) _ = _
    have e : tokStep ⟨0, 0, out⟩ (.num w) = ⟨0, 0, out ++ [w]⟩ := by simp [tokStep]
    rw [e]; exact this.trans (by simp)

/-- **The transducer emits the serialization.** -/
theorem tokRun_parse : ∀ (n : Nat) (ts : List Tok) (s : Stmt) (r : List Tok) (out : List Nat),
    parseN n ts = some (s, r) → tokRun ⟨0, 0, out⟩ ts = tokRun ⟨0, 0, out ++ ser s⟩ r := by
  intro n
  induction n with
  | zero => intro ts s r out h; simp [parseN] at h
  | succ n ih =>
    intro ts s r out h
    match ts with
    | .kw .S :: ts =>
      simp only [parseN] at h
      split at h
      · rename_i a ts1 h1
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨b, ts2⟩, h2, he⟩ := h
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp only [tokRun, List.foldl_cons] at ih ⊢
        simp only [tokStep, Kw.k, Kw.z, Kw.tmpl]
        rw [ih _ _ _ _ h1, ih _ _ _ _ h2]; simp [ser]
      · simp at h
    | .kw .I :: .num rr :: ts =>
      simp only [parseN] at h
      split at h
      · rename_i a ts1 h1
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨b, ts2⟩, h2, he⟩ := h
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp only [tokRun, List.foldl_cons] at ih ⊢
        simp only [tokStep, Kw.k, Kw.z, Kw.tmpl]
        simp only [Nat.zero_sub, if_true, List.replicate_zero, List.append_nil]
        rw [ih _ _ _ _ h1, ih _ _ _ _ h2]; simp [ser]
      · simp at h
    | .kw .W :: .num rr :: ts =>
      simp only [parseN, Option.map_eq_some_iff] at h
      obtain ⟨⟨a, ts1⟩, h1, he⟩ := h
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp only [tokRun, List.foldl_cons] at ih ⊢
      simp only [tokStep, Kw.k, Kw.z, Kw.tmpl]
      simp only [Nat.zero_sub, if_true, List.replicate_zero, List.append_nil]
      rw [ih _ _ _ _ h1]; simp [ser]
    | .kw .A :: .num k :: ts =>
      simp only [parseN] at h
      split at h
      · rename_i ws ts1 hn
        split at h
        · rename_i D _
          split at h
          · rename_i hD
            simp at h; obtain ⟨rfl, rfl⟩ := h
            obtain ⟨rfl, hl⟩ := nums_spec _ _ _ _ hn
            have hk : D.length = k := by
              have := assemble_length D; rw [hD] at this; omega
            simp only [tokRun, List.foldl_cons] at ih ⊢
            simp only [tokStep, Kw.k, Kw.z, Kw.tmpl]
            simp only [Nat.zero_sub, if_true, List.replicate_zero, List.append_nil]
            have := tokRun_nums ws (out ++ [4] ++ [k]) ts1
            simp only [tokRun] at this; rw [this]; simp [ser, hD, hk]
          · simp at h
        · simp at h
      · simp at h
    | .kw .L :: .num d :: .num v :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | .kw .P :: .num d :: .num a :: .num b :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | .kw .M :: .num d :: .num a :: .num b :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | .kw .R :: .num d :: .num a :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | .kw .T :: .num a :: .num v :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | .kw .F :: ts =>
      simp [parseN] at h; obtain ⟨rfl, rfl⟩ := h
      simp [tokRun, tokStep, Kw.k, Kw.z, Kw.tmpl, ser, encode]
    | [] => simp [parseN] at h
    | .num _ :: _ => simp [parseN] at h
    | .kw .I :: [] | .kw .I :: .kw _ :: _ | .kw .W :: [] | .kw .W :: .kw _ :: _
    | .kw .A :: [] | .kw .A :: .kw _ :: _ => simp [parseN] at h
    | .kw .L :: [] | .kw .L :: .kw _ :: _ | .kw .L :: .num _ :: [] | .kw .L :: .num _ :: .kw _ :: _
    | .kw .R :: [] | .kw .R :: .kw _ :: _ | .kw .R :: .num _ :: [] | .kw .R :: .num _ :: .kw _ :: _
    | .kw .T :: [] | .kw .T :: .kw _ :: _ | .kw .T :: .num _ :: [] | .kw .T :: .num _ :: .kw _ :: _
      => simp [parseN] at h
    | .kw .P :: [] | .kw .P :: .kw _ :: _ | .kw .P :: .num _ :: [] | .kw .P :: .num _ :: .kw _ :: _
    | .kw .P :: .num _ :: .num _ :: [] | .kw .P :: .num _ :: .num _ :: .kw _ :: _
    | .kw .M :: [] | .kw .M :: .kw _ :: _ | .kw .M :: .num _ :: [] | .kw .M :: .num _ :: .kw _ :: _
    | .kw .M :: .num _ :: .num _ :: [] | .kw .M :: .num _ :: .num _ :: .kw _ :: _
      => simp [parseN] at h

/-- **Text-level statement.** If the reference parser accepts `cs` as `s`, the
streaming character transducer (flushed by the terminator) emits exactly
`ser s`, ending with no pending operands. -/
theorem fin_lex_parse {cs : List Nat} {s : Stmt} (h : parse cs = some s) :
    fin cs (none, ⟨0, 0, []⟩) = ⟨0, 0, ser s⟩ := by
  rw [fin_lex]
  unfold parse at h
  split at h
  · rename_i s' hp; simp at h; subst h
    have := tokRun_parse _ _ _ _ [] hp
    simpa [lex, tokRun] using this
  · simp at h

/-! ## Examples -/

example : parseString "S L 1 5 W 1 M 1 1 2" =
    some (.seq (.basic (.li 1 5)) (.whilenz 1 (.basic (.sub 1 1 2)))) := rfl

example : parseString "I 3 F A 1 0 7 42 0" = some (.ifz 3 (.basic .fence) (.asm [.basic (.li 7 42)])) :=
  rfl

end FormLang.Front
