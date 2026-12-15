import FormLang.Front.Syntax
import FormLang.Stage1.Scan

/-! The Sys syntax tree of `bootstrap/affine.form`. The numbered operands below
are checked against the file by `source_parse`, not trusted as a transcription. -/
namespace FormLang.Stage2.AffineGuest
open Isa SelfHost.Stage1

/-- The checked-in file, before removing comments. -/
def source : String := include_str "../../bootstrap/affine.form"

/-- As in the direct guest build: take the part before `#` of each LF line,
strip indentation and trailing whitespace, and join nonempty lines by LF.
There are no imports, declarations, named registers or non-ASCII characters
in this source. This is not a correctness claim about the module resolver. -/
def text : List Nat :=
  let lines := (source.toList.map Char.toNat).splitOn 10
  let clean := lines.map fun line =>
    let body := line.takeWhile (· != 35)
    ((body.dropWhile (· ≤ 32)).reverse.dropWhile (· ≤ 32)).reverse
  List.intercalate [10] (clean.filter (!·.isEmpty))

/-- Join two blocks keeping exactly the right-associated `S` nodes of the file. -/
def before : Stmt → Stmt → Stmt
  | .seq a b, k => .seq a (before b k)
  | a, k => .seq a k

def clearBody : Stmt :=
  subI 5 5 1 ⨾ li 6 100 ⨾ addI 6 6 5 ⨾ stI 6 2 ⨾
  li 6 200 ⨾ addI 6 6 5 ⨾ stI 6 2

def seed : Stmt :=
  li 6 100 ⨾ addI 6 6 3 ⨾ stI 6 1 ⨾ li 6 200 ⨾ addI 6 6 3 ⨾ stI 6 1

def header : Stmt :=
  li 7 524288 ⨾ ldI 8 7 ⨾ addI 7 7 1 ⨾ ldI 9 7 ⨾ addI 7 7 1 ⨾
  ldI 10 7 ⨾ addI 7 7 1 ⨾ li 11 100

def opRead : Stmt :=
  subI 8 8 1 ⨾ ldI 12 7 ⨾ addI 7 7 1 ⨾ ldI 13 7 ⨾ addI 13 13 11 ⨾
  addI 7 7 1 ⨾ ldI 14 7 ⨾ addI 7 7 1 ⨾ ldI 15 7 ⨾ addI 7 7 1

def opWrite : Stmt :=
  .ifz 12 (stI 13 14)
    (addI 14 14 11 ⨾ addI 15 15 11 ⨾ ldI 14 14 ⨾ ldI 15 15 ⨾ addI 14 14 15 ⨾ stI 13 14)

def opBody : Stmt := before opRead opWrite

def termBody : Stmt :=
  subI 9 9 1 ⨾ ldI 12 7 ⨾ addI 7 7 1 ⨾ ldI 14 7 ⨾ addI 7 7 1 ⨾
  .ifz 12 (.basic .fence) (addI 14 14 17 ⨾ ldI 14 14) ⨾ addI 16 16 14

def compareOut : Stmt :=
  addI 10 10 11 ⨾ ldI 10 10 ⨾ subI 18 10 16 ⨾ subI 19 16 10 ⨾
  .ifz 18 (.basic .fence) (li 4 0) ⨾ .ifz 19 (.basic .fence) (li 4 0)

def pointBody : Stmt :=
  subI 3 3 1 ⨾ li 5 27 ⨾ .whilenz 5 clearBody ⨾
  before seed (before header (.whilenz 8 opBody ⨾ li 16 0 ⨾ li 17 200 ⨾
    .whilenz 9 termBody ⨾ compareOut))

def program : Stmt :=
  li 1 1 ⨾ li 2 0 ⨾ li 3 28 ⨾ li 4 1 ⨾ .whilenz 3 pointBody ⨾ li 20 524287 ⨾ stI 20 4

section
deriving instance DecidableEq for Basic, Instr, Stmt

-- Only the fixed parser identity is evaluated, never any guest inputs.
-- Rewrite the literal roundtrip first to avoid quadratic UTF-8 decoding.
theorem source_parse : Front.parse text = some program := by
  unfold text source
  rw [String.toList_ofList]
  decide +kernel

attribute [-instance] instDecidableEqBasic instDecidableEqInstr instDecidableEqStmt
end

end FormLang.Stage2.AffineGuest
