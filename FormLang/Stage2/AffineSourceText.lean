import FormLang.Stage2.AffineSourceLex
import FormLang.Stage2.AffineCheck

/-! The token grammar and its executable reader. A successful derivation
identifies the destination and the entire ordered list of RHS terms, with
repetitions. Inputs denote reads from the *initial* bank. -/
namespace FormLang.Stage2.AffineSource
open AffineCheck

-- Fixed ASCII tokens: theorem, by, affine.
def theoremWord : Token := [116,104,101,111,114,101,109]
def byWord : Token := [98,121]
def affineWord : Token := [97,102,102,105,110,101]

abbrev NameChar (c : Nat) : Prop :=
  c = 95 ∨ (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)

def ValidName (name : Token) : Prop := name ≠ [] ∧ ∀ c ∈ name, NameChar c

/-- `in` with a one- or two-digit suffix, or a one- to twenty-digit literal.
`Reg` and `Word` impose the *additional* value bounds 27 and 2^64. -/
inductive Atom : Token → Term → Prop where
  | input {ds} {r : Reg} : Number 2 ds r.val → Atom (105 :: 110 :: ds) (.input r)
  | lit {ds} {v : Word} : Number 20 ds v.toNat → Atom ds (.lit v)

/-- `TERM (+ TERM)* by affine`, through the very last token. -/
inductive Tail : List Token → List Term → Prop where
  | last {w t} : Atom w t → Tail [w, byWord, affineWord] [t]
  | plus {w t ws ts} : Atom w t → Tail ws ts → Tail (w :: [43] :: ws) (t :: ts)

/-- Whole-token grammar of `theorem NAME : outN = ...`. -/
inductive Declaration : List Token → Reg → List Term → Prop where
  | intro {name ds rest terms} {out : Reg} : ValidName name → Number 2 ds out.val →
      Tail rest terms →
      Declaration (theoremWord :: name :: [58] :: (111 :: 117 :: 116 :: ds) :: [61] :: rest) out terms

/-- A declarative relation on literal payload bytes, independent of the reader. -/
def Equation (text : List Nat) (out : Reg) (terms : List Term) : Prop :=
  Line text ∧ ∃ ts, Tokens text ts ∧ Declaration ts out terms

private theorem Tail.count {ts terms} (h : Tail ts terms) :
    0 < terms.length ∧ ts.length = 2 * terms.length + 1 := by
  induction h with
  | last => exact ⟨Nat.zero_lt_succ _, rfl⟩
  | plus _ _ ih => simp only [List.length_cons]; omega

/-- The publication limit follows from tokenization, not an assumed count. -/
theorem Equation.count {text out terms} (h : Equation text out terms) :
    0 < terms.length ∧ 2 * terms.length + 6 ≤ text.length := by
  obtain ⟨_, _, toks, decl⟩ := h
  cases decl with
  | intro _ _ tail =>
    have len := toks.length_le
    have := tail.count
    simp only [List.length_cons] at len
    omega

private def nameOK (name : Token) : Bool :=
  decide (name ≠ []) && name.all (fun c => decide (NameChar c))

private theorem nameOK_iff (name : Token) : nameOK name = true ↔ ValidName name := by
  simp only [nameOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, ValidName]

-- Invalid long suffixes are rejected regardless of whether they would give
-- the register or syntax diagnostic. The width check counts leading zeros.
def readReg (ds : Token) : Option Reg := do
  let n ← number 2 ds
  if h : n < 27 then some ⟨n,h⟩ else none

theorem readReg_iff (ds : Token) (r : Reg) : readReg ds = some r ↔ Number 2 ds r.val := by
  constructor
  · intro h
    obtain ⟨n, parse, ok⟩ := Option.bind_eq_some_iff.mp h
    split at ok <;> try contradiction
    cases ok
    exact ((number_iff ..).mp parse).1
  · intro num
    have h := (number_iff ..).mpr ⟨num, Nat.lt_trans r.isLt (by decide)⟩
    simp [readReg, h, r.isLt]

def readLit (ds : Token) : Option Word := (number 20 ds).map (BitVec.ofNat 64)

theorem readLit_iff (ds : Token) (v : Word) : readLit ds = some v ↔ Number 20 ds v.toNat := by
  constructor
  · intro h
    obtain ⟨n, parse, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨num, bound⟩ := (number_iff ..).mp parse
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using num
  · intro num
    simp [readLit, (number_iff ..).mpr ⟨num, v.isLt⟩]

def readAtom : Token → Option Term
  | 105 :: 110 :: ds => (readReg ds).map Term.input
  | w => (readLit w).map Term.lit

theorem readAtom_iff (w : Token) (t : Term) : readAtom w = some t ↔ Atom w t := by
  constructor
  · intro h
    unfold readAtom at h
    split at h
    · obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .input ((readReg_iff ..).mp read)
    · obtain ⟨_, read, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .lit ((readLit_iff ..).mp read)
  · intro atom
    cases atom with
    | input h => rw [readAtom, (readReg_iff ..).mpr h]; rfl
    | lit h =>
      unfold readAtom
      split
      · have := h.digits 105 (by simp)
        omega
      · rw [(readLit_iff ..).mpr h]; rfl

private def readTail : List Token → List Term → Option (List Term)
  | w :: sep :: rest, acc => do
    let t ← readAtom w
    if sep = [43] then readTail rest (t :: acc)
    else if sep = byWord ∧ rest = [affineWord] then some (t :: acc).reverse
    else none
  | _, _ => none

private theorem tail_sound {ts acc result} (h : readTail ts acc = some result) :
    ∃ terms, Tail ts terms ∧ result = acc.reverse ++ terms := by
  match ts with
  | [] | [_] => contradiction
  | w :: sep :: rest =>
    rw [readTail] at h
    obtain ⟨t, a, next⟩ := Option.bind_eq_some_iff.mp h
    have atom := (readAtom_iff ..).mp a
    split at next
    · subst sep
      obtain ⟨terms, tail, eq⟩ := tail_sound next
      exact ⟨_, .plus atom tail, by simp [eq]⟩
    split at next <;> try contradiction
    rename_i endTokens
    obtain ⟨rfl, rfl⟩ := endTokens
    cases next
    exact ⟨_, .last atom, List.reverse_cons⟩
termination_by structural ts

private theorem tail_complete {ts terms} (h : Tail ts terms) (acc) :
    readTail ts acc = some (acc.reverse ++ terms) := by
  induction h generalizing acc with
  | last a =>
    have ne : byWord ≠ [43] := by decide
    simp [readTail, (readAtom_iff ..).mpr a, ne]
  | plus a _ ih => simp [readTail, (readAtom_iff ..).mpr a, ih]

def readDeclaration : List Token → Option (Reg × List Term)
  | kw :: name :: colon :: (111 :: 117 :: 116 :: ds) :: eq :: rest =>
    if kw = theoremWord ∧ nameOK name ∧ colon = [58] ∧ eq = [61] then do
      let out ← readReg ds
      let terms ← readTail rest []
      some (out, terms)
    else none
  | _ => none

theorem readDeclaration_iff (ts : List Token) (out : Reg) (terms : List Term) :
    readDeclaration ts = some (out, terms) ↔ Declaration ts out terms := by
  constructor
  · intro h
    unfold readDeclaration at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i header
    obtain ⟨rfl, name, rfl, rfl⟩ := header
    obtain ⟨r, parsed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, tail, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨_, t, rfl⟩ := tail_sound tail
    exact .intro ((nameOK_iff ..).mp name) ((readReg_iff ..).mp parsed) t
  · rintro ⟨name, num, tail⟩
    rw [readDeclaration, ite_eq_left ⟨rfl, (nameOK_iff ..).mpr name, rfl, rfl⟩,
      (readReg_iff ..).mpr num, tail_complete tail []]
    rfl

def readEquation (text : List Nat) : Option (Reg × List Term) :=
  if lineOK text then readDeclaration (tokenize text) else none

theorem readEquation_iff (text : List Nat) (out : Reg) (terms : List Term) :
    readEquation text = some (out, terms) ↔ Equation text out terms := by
  unfold readEquation Equation
  simp only [← lineOK_iff, ← tokenize_iff, ← readDeclaration_iff]
  split <;> simp_all

end FormLang.Stage2.AffineSource
