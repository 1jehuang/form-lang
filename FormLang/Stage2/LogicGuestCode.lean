import FormLang.Stage2.AffineGuestCode

/-! Sys blocks for the shipped logic checker. `source_parse` checks their
composition against the real file, including every branch and loop. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost.Stage1 AffineGuest

def source : String := include_str "../../bootstrap/logic.form"

/-- Direct guest build input: remove `#` comments and trim nonempty LF lines.
The file is ASCII Sys with no imports, named registers or declarations. -/
def text : List Nat :=
  let lines := (source.toList.map Char.toNat).splitOn 10
  let clean := lines.map fun line =>
    let body := line.takeWhile (· != 35)
    ((body.dropWhile (· ≤ 32)).reverse.dropWhile (· ≤ 32)).reverse
  List.intercalate [10] (clean.filter (!·.isEmpty))

def nop : Stmt := .basic .fence

def setup : Stmt :=
  li 1 1 ⨾ li 2 2 ⨾ li 3 1 ⨾ li 4 524288 ⨾ ldI 5 4 ⨾ addI 4 4 1 ⨾ ldI 9 4 ⨾
  addI 4 4 1 ⨾ li 7 6000 ⨾ li 8 24000 ⨾ stI 7 9 ⨾ stI 8 9 ⨾ addI 11 7 1 ⨾
  li 10 0 ⨾ stI 11 10 ⨾ addI 6 7 2 ⨾ stI 6 9 ⨾ addI 11 6 1 ⨾ li 10 0 ⨾ stI 11 10 ⨾
  li 25 0 ⨾ li 26 50000 ⨾ addI 26 26 6 ⨾ stI 26 25

def readStep : Stmt :=
  subI 5 5 1 ⨾ subI 12 6 7 ⨾ .ifz 12 (li 3 0) nop ⨾ ldI 9 6 ⨾ addI 11 6 1 ⨾ ldI 10 11 ⨾
  ldI 12 4 ⨾ addI 4 4 1 ⨾ ldI 13 4 ⨾ addI 4 4 1 ⨾ ldI 23 4 ⨾ addI 4 4 1 ⨾
  li 26 50000 ⨾ addI 26 26 6

/-- Both the primary hypothesis read and the argument read of `mp`.
Out-of-range indices are redirected to the initialized sentinel. -/
def getHyp (r d : Nat) : Stmt :=
  .ifz r (li 3 0) nop ⨾ subI 16 r 10 ⨾ .ifz 16 nop (li 3 0 ⨾ li r 0) ⨾
  addI 16 8 r ⨾ ldI d 16

def choose : Stmt :=
  li 14 0 ⨾ addI 14 9 14 ⨾ subI 15 12 1 ⨾ li 16 6 ⨾ subI 19 12 16 ⨾
  subI 20 16 12 ⨾ addI 19 19 20 ⨾ .ifz 19 (li 15 0) nop

def getNode : Stmt :=
  ldI 15 14 ⨾ addI 16 14 1 ⨾ ldI 17 16 ⨾ addI 16 16 1 ⨾ ldI 18 16

def doExact : Stmt :=
  subI 20 14 9 ⨾ subI 21 9 14 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0) ⨾ subI 6 6 2

def doIntro : Stmt :=
  addI 10 10 1 ⨾ addI 16 8 10 ⨾ stI 16 17 ⨾ stI 11 10 ⨾ stI 6 18

def doApply : Stmt :=
  subI 20 18 9 ⨾ subI 21 9 18 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0) ⨾ stI 6 17

def doSplit : Stmt :=
  stI 6 18 ⨾ ldI 16 26 ⨾ addI 26 26 2 ⨾ stI 26 16 ⨾ addI 6 6 2 ⨾ stI 6 17 ⨾
  addI 11 6 1 ⨾ stI 11 10

def doCases : Stmt :=
  addI 10 10 1 ⨾ addI 16 8 10 ⨾ stI 16 17 ⨾ addI 10 10 1 ⨾ addI 16 8 10 ⨾
  stI 16 18 ⨾ stI 11 10

def tagTest : Stmt :=
  subI 19 12 2 ⨾ .ifz 19 nop (subI 12 19 1) ⨾ addI 20 12 1 ⨾ subI 21 15 20 ⨾
  subI 22 20 15 ⨾ addI 21 21 22 ⨾ .ifz 21 nop (li 3 0)

def connective : Stmt :=
  before tagTest (.ifz 12 (.ifz 19 doIntro doApply) (.ifz 19 doSplit doCases) ⨾ nop)

def normal : Stmt :=
  subI 19 12 2 ⨾ subI 20 2 12 ⨾ addI 19 19 20 ⨾ .ifz 19 doExact connective

def appendResult : Stmt := addI 10 10 1 ⨾ addI 16 8 10 ⨾ stI 16 18 ⨾ stI 11 10

def mpTag : Stmt :=
  subI 20 15 1 ⨾ subI 21 1 15 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0)

def mpArg : Stmt :=
  subI 20 16 17 ⨾ subI 21 17 16 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0)

def doMp : Stmt := before mpTag (before (getHyp 23 16) (before mpArg appendResult))

def propositional : Stmt := li 24 4 ⨾ subI 24 12 24 ⨾ .ifz 24 normal doMp

def universalTest : Stmt :=
  li 19 3 ⨾ subI 20 15 19 ⨾ subI 21 19 15 ⨾ addI 20 20 21 ⨾ .ifz 20 nop (li 3 0) ⨾
  .ifz 23 (li 3 0) nop ⨾ subI 20 23 18 ⨾ .ifz 20 nop (li 3 0)

def readInstance : Stmt :=
  subI 20 23 1 ⨾ addI 17 17 20 ⨾ ldI 18 17 ⨾ ldI 19 26 ⨾ subI 24 24 1

def doGeneralize : Stmt :=
  addI 25 25 1 ⨾ subI 20 23 25 ⨾ subI 21 25 23 ⨾ addI 20 20 21 ⨾
  .ifz 20 nop (li 3 0) ⨾ li 20 80000 ⨾ addI 20 20 25 ⨾ stI 20 19 ⨾ stI 26 25 ⨾ stI 6 18

def walk : Stmt :=
  subI 20 23 19 ⨾ subI 21 19 23 ⨾ addI 20 20 21 ⨾
  .ifz 20 (li 22 1 ⨾ li 19 0) (li 20 80000 ⨾ addI 20 20 19 ⨾ ldI 19 20)

def doAt : Stmt := li 22 0 ⨾ .whilenz 19 walk ⨾ .ifz 22 (li 3 0) nop ⨾ appendResult

def universal : Stmt :=
  before universalTest (.ifz 3 nop (before readInstance (.ifz 24 doGeneralize doAt)))

def dispatch : Stmt := li 24 5 ⨾ subI 24 12 24 ⨾ .ifz 24 propositional universal

def stopOnError : Stmt := .ifz 3 (li 5 0) nop

def body : Stmt := before readStep (before choose
  (.ifz 15 nop (getHyp 13 14) ⨾ before getNode (before dispatch stopOnError)))

def finish : Stmt := subI 12 6 7 ⨾ .ifz 12 nop (li 3 0) ⨾ li 4 524287 ⨾ stI 4 3

def program : Stmt := before setup (.whilenz 5 body ⨾ finish)

section
attribute [local instance] AffineGuest.instDecidableEqStmt

-- Fixed-file identity only. No input frame or guest run is evaluated here.
theorem source_parse : Front.parse text = some program := by
  unfold text source
  rw [String.toList_ofList]
  decide +kernel
end

end FormLang.Stage2.LogicGuest
