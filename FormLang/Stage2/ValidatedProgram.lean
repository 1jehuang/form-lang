import FormLang.Stage2.SysCanonical
import FormLang.Stage2.ValidationSys

/-! Read-only streaming validator. Slots (r6) count pending statements. Mode
(r7) is zero at a statement boundary, 1..3 for remaining operands, 4 for
an assembly count and 5..8 for the four fields of a raw record. r12 counts
records, not words. r23 is sticky failure. Stop at the first error. -/
namespace FormLang.Stage2.Validated
open Isa SelfHost Front SysCodegen
namespace Program

/-- Track block grouping without normalizing the entire Sys generator. -/
structure Block where
  src : Sys.Sys Unit
  stmt : Stmt
  emits : Emits src stmt

def seq (a b : Block) : Block :=
  ⟨thenBlock a.src b.src, .seq a.stmt b.stmt, seq_ok a.emits b.emits⟩
def branch (r : Nat) (a b : Block) : Block :=
  ⟨Sys.ifZero (Sys.arg r) a.src b.src, .ifz r a.stmt b.stmt, branch_ok _ a.emits b.emits⟩
def loop (r : Nat) (a : Block) : Block :=
  ⟨Sys.whileNz (Sys.arg r) a.src, .whilenz r a.stmt, loop_ok _ a.emits⟩
def li (r n : Nat) : Block := ⟨Sys.setImm (Sys.arg r) n, .basic (.li r n), emit_ok _⟩
def add (d a b : Nat) : Block :=
  ⟨Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b), .basic (.add d a b), emit_ok _⟩
def sub (d a b : Nat) : Block :=
  ⟨Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b), .basic (.sub d a b), emit_ok _⟩
def load : Block := ⟨setLoad (Sys.arg 3) (Sys.arg 1), .basic (.ld 3 1), emit_ok _⟩
def nop : Block := ⟨Sys.emit .skip, .skip, emit_ok _⟩
local infixr:30 " >>> " => seq

def fail := li 23 1
def takeKw : Kw → Block
  | .S => add 6 6 8
  | .I => add 6 6 8 >>> li 7 1
  | .W => li 7 1
  | .A => sub 6 6 8 >>> li 7 4
  | k => sub 6 6 8 >>> li 7 k.k

def keyword (k : Kw) := branch 7 (branch 6 fail (takeKw k)) fail
def eqTest (n : Nat) := li 9 n >>> sub 10 3 9 >>> sub 9 9 3 >>> add 9 9 10
def chain : List Kw → Block
  | [] => nop
  | k :: ks => eqTest k.code >>> branch 9 (keyword k) (chain ks)

def record : Block := ⟨SysCanonical.check, Sys.gen SysCanonical.check, SysCanonical.check_emits⟩
def copy (d : Nat) := add d 4 2
def field (d : Nat) := copy d >>> add 7 7 8
def last := copy 20 >>> record >>> sub 12 12 8 >>> branch 12 (li 7 0) (li 7 5)
def header := copy 12 >>> branch 12 (li 7 0) (li 7 5)
def numeric := branch 7 fail <|
  li 9 3 >>> sub 9 7 9 >>> branch 9 (sub 7 7 8) (
    sub 9 9 8 >>> branch 9 header (
    sub 9 9 8 >>> branch 9 (field 17) (
    sub 9 9 8 >>> branch 9 (field 18) (
    sub 9 9 8 >>> branch 9 (field 19) last))))
def flush := branch 5 nop numeric >>> li 4 0 >>> li 5 0

def digit := add 10 4 4 >>> add 11 10 10 >>> add 11 11 11 >>> add 11 11 10 >>>
  li 10 48 >>> sub 10 3 10 >>> add 4 11 10 >>> li 5 1
/-- Check the upper bound before any doubling. 2^64 - 1 ends in 5. -/
def checkedDigit := li 9 53 >>> sub 9 3 9 >>>
  branch 9 (li 9 1844674407370955161) (li 9 1844674407370955160) >>>
  sub 9 4 9 >>> branch 9 digit fail
def digitTest := li 9 48 >>> sub 9 9 3 >>> li 10 57 >>> sub 10 3 10 >>> add 9 9 10
def character := digitTest >>> branch 9 checkedDigit (flush >>> branch 23 (chain allKw) nop)
def advance := branch 23 (add 1 1 8 >>> load) (li 3 0)
def init := li 1 TXT >>> li 2 0 >>> li 4 0 >>> li 5 0 >>> li 6 1 >>> li 7 0 >>>
  li 8 1 >>> li 23 0 >>> load
def finish := branch 23 (flush >>> branch 6 (branch 7 nop fail) fail) nop
def program := init >>> loop 3 (character >>> advance) >>> finish
end Program

def check : Sys.Sys Unit := Program.program.src

theorem check_gen : Sys.gen check = Program.program.stmt := emits_gen Program.program.emits 16

theorem check_code : ValidationSys.Code check (Sys.gen check) := by
  rw [check_gen]
  have h := Program.program.emits
  unfold Emits at h
  unfold ValidationSys.Code
  intro n
  exact h ⟨n, .skip⟩

def WordsFit (cs : List Nat) : Prop := ∀ n, Tok.num n ∈ lex cs → n < 2^64
end FormLang.Stage2.Validated
