import FormLang.Stage2.Validation
import FormLang.Sys.Core

/-!
# The streaming frontend constructed in the high-level Sys API

This is an explicit Sys port, not `emit Front.front` or a generic Stmt embedding.
Register names use the frontend ABI, and each arithmetic, memory and control
operation is constructed with the Sys API. `setLoad` supplies the in-place
load missing from that API. `thenBlock` preserves explicit block grouping,
so generated code is definitionally identical to the already verified machine.

This ports the accepted-input frontend. It does not add syntax rejection.
-/

set_option linter.deprecated false

namespace FormLang.Stage2.ValidationSys
open Isa SelfHost SelfHost.Stage1 Front

/-- Load into an existing ABI register, the in-place companion of `Sys.load`. -/
def setLoad (dst ptr : Sys.Exp) : Sys.Sys Unit :=
  Sys.emit (.basic (.ld dst.reg ptr.reg))

/-- Sequence two explicit high-level blocks, retaining their source grouping. -/
def thenBlock (first second : Sys.Sys Unit) : Sys.Sys Unit := do
  let (_, a) ← Sys.block first
  let (_, b) ← Sys.block second
  Sys.emit (.seq a b)

local infixr:30 " >>> " => thenBlock

private def imm (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def load (d a : Nat) := setLoad (Sys.arg d) (Sys.arg a)
private def store (a v : Nat) := Sys.store (Sys.arg a) (Sys.arg v)
private def branch (r : Nat) := Sys.ifZero (Sys.arg r)

/-- One output word, built from constant, store and in-place addition. -/
def emitWord (v : Nat) : Sys.Sys Unit :=
  imm 9 v >>> store 2 9 >>> add 2 2 8

def emitWords : List Nat → Sys.Sys Unit
  | [] => pure ()
  | v :: vs => emitWord v >>> emitWords vs

def keyword (k : Kw) : Sys.Sys Unit :=
  emitWords k.tmpl >>> imm 6 k.k >>> imm 7 k.z

def equalTest (n : Nat) : Sys.Sys Unit :=
  imm 9 n >>> sub 10 3 9 >>> sub 9 9 3 >>> add 9 9 10

def keywords : List Kw → Sys.Sys Unit
  | [] => pure ()
  | k :: ks => equalTest k.code >>> branch 9 (keyword k) (keywords ks)

def numeral : Sys.Sys Unit :=
  store 2 4 >>> add 2 2 8 >>> imm 9 0 >>> store 2 9 >>> sub 6 6 8 >>>
  branch 6 (add 2 2 7 >>> imm 7 0) (pure ())

def flushNumber : Sys.Sys Unit :=
  branch 5 (pure ()) numeral >>> imm 4 0 >>> imm 5 0

def digit : Sys.Sys Unit :=
  add 10 4 4 >>> add 11 10 10 >>> add 11 11 11 >>> add 11 11 10 >>> imm 10 48 >>>
  sub 10 3 10 >>> add 4 11 10 >>> imm 5 1

def digitTest : Sys.Sys Unit :=
  imm 9 48 >>> sub 9 9 3 >>> imm 10 57 >>> sub 10 3 10 >>> add 9 9 10

def character : Sys.Sys Unit :=
  digitTest >>> branch 9 digit (flushNumber >>> keywords allKw)

/-- High-level Sys construction of the production streaming frontend. -/
def frontend : Sys.Sys Unit :=
  imm 1 TXT >>> imm 2 IN >>> imm 8 1 >>> imm 4 0 >>> imm 5 0 >>> imm 6 0 >>> imm 7 0 >>>
  load 3 1 >>> Sys.whileNz (Sys.arg 3) (character >>> add 1 1 8 >>> load 3 1) >>> character

/-- Code-generation invariant, preserving the ABI register allocator. -/
def Code (m : Sys.Sys Unit) (s : Stmt) :=
  ∀ n, m ⟨n, .skip⟩ = ((), ⟨n, s⟩)

theorem code_seq {a b : Sys.Sys Unit} {sa sb : Stmt}
    (ha : Code a sa) (hb : Code b sb) : Code (thenBlock a b) (.seq sa sb) := by
  intro n
  change (let r1 := a ⟨n, .skip⟩; let r2 := b ⟨r1.2.next, .skip⟩;
    ((), Sys.Gen.mk r2.2.next (.seq r1.2.code r2.2.code))) = ((), Sys.Gen.mk n (.seq sa sb))
  rw [ha n]
  dsimp only
  rw [hb n]

private theorem code_if {a b : Sys.Sys Unit} {sa sb : Stmt} (r : Nat)
    (ha : Code a sa) (hb : Code b sb) : Code (Sys.ifZero (Sys.arg r) a b) (.ifz r sa sb) := by
  intro n
  change (let r1 := a ⟨n, .skip⟩; let r2 := b ⟨r1.2.next, .skip⟩;
    ((), Sys.Gen.mk r2.2.next (.ifz r r1.2.code r2.2.code))) = ((), Sys.Gen.mk n (.ifz r sa sb))
  rw [ha n]
  dsimp only
  rw [hb n]

private theorem code_while {a : Sys.Sys Unit} {sa : Stmt} (r : Nat)
    (ha : Code a sa) : Code (Sys.whileNz (Sys.arg r) a) (.whilenz r sa) := by
  intro n
  change (let r1 := a ⟨n, .skip⟩;
    ((), Sys.Gen.mk r1.2.next (.whilenz r r1.2.code))) = ((), Sys.Gen.mk n (.whilenz r sa))
  rw [ha n]

/-- Close a generator equality abstractly, without unfolding concrete code. -/
theorem code_gen {m : Sys.Sys Unit} {s : Stmt} (h : Code m s) : Sys.gen m = s :=
  congrArg (fun p => p.2.code) (h 16)

attribute [irreducible] Code

private theorem code_emitWords (vs : List Nat) : Code (emitWords vs) (Front.emitL vs) := by
  induction vs with
  | nil => unfold Code; intro n; rfl
  | cons v vs ih =>
    apply code_seq
    · apply code_seq
      · unfold Code; intro n; rfl
      · apply code_seq <;> (unfold Code; intro n; rfl)
    · exact ih

private theorem code_keyword (k : Kw) : Code (keyword k) (Front.kwCode k) := by
  apply code_seq
  · exact code_emitWords _
  · apply code_seq <;> (unfold Code; intro n; rfl)

private theorem code_keywords (ks : List Kw) : Code (keywords ks) (Front.kwChain ks) := by
  induction ks with
  | nil => unfold Code; intro n; rfl
  | cons k ks ih =>
    apply code_seq
    · repeat first | apply code_seq | (unfold Code; intro n; rfl)
    · apply code_if
      · exact code_keyword _
      · exact ih

private theorem code_digitTest : Code digitTest Front.digTest := by
  repeat first | apply code_seq | (unfold Code; intro n; rfl)

private theorem code_digit : Code digit Front.digit := by
  repeat first | apply code_seq | (unfold Code; intro n; rfl)

private theorem code_numeral : Code numeral Front.numEmit := by
  iterate 5
    apply code_seq
    · unfold Code; intro n; rfl
  apply code_if
  · apply code_seq <;> (unfold Code; intro n; rfl)
  · unfold Code; intro n; rfl

private theorem code_flushNumber : Code flushNumber Front.flush := by
  apply code_seq
  · apply code_if
    · unfold Code; intro n; rfl
    · exact code_numeral
  · apply code_seq <;> (unfold Code; intro n; rfl)

private theorem code_character : Code character Front.body := by
  apply code_seq
  · exact code_digitTest
  · apply code_if
    · exact code_digit
    · apply code_seq
      · exact code_flushNumber
      · exact code_keywords _

/-- Full generator-state equality, proved compositionally at every allocator position. -/
theorem frontend_code : Code frontend Front.front := by
  iterate 8
    apply code_seq
    · unfold Code; intro n; rfl
  apply code_seq
  · apply code_while
    apply code_seq
    · exact code_character
    · apply code_seq <;> (unfold Code; intro n; rfl)
  · exact code_character

/-- Exact source-code equality. The generic projection lemma avoids unfolding
the whole concrete state monad during kernel checking. -/
theorem frontend_gen : Sys.gen frontend = Front.front :=
  code_gen frontend_code

/-- Every accepted bounded NUL-free input is compiled by the Sys frontend to
exactly the serialization accepted by the Lean reference parser. -/
theorem frontend_correct (cs : List Nat) (s : Stmt) (hp : parse cs = some s)
    (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt) (hin : At st.mem TXT (cs ++ [0]))
    (hlen : TXT + cs.length < IN) :
    Runs (Sys.gen frontend) st fun out => At out.mem IN (ser s) := by
  rw [frontend_gen]
  exact Front.front_correct cs s hp hz st hin hlen

/-- The Sys frontend has the same exact ISA image as the verified machine. -/
theorem frontend_image :
    assemble (compile (Sys.gen frontend)) = assemble (compile Front.front) := by
  rw [frontend_gen]

/-- Arbitrary bounded NUL-free streams also terminate, without claiming syntax
validation. The malformed-input witness in `Validation` therefore still applies. -/
theorem frontend_total (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    Runs (Sys.gen frontend) st fun out => At out.mem IN (fin cs (none, ⟨0, 0, []⟩)).out := by
  rw [frontend_gen]
  exact Validation.front_total cs hz st hin hlen

end FormLang.Stage2.ValidationSys
