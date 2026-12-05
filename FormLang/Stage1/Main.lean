import FormLang.Stage1.Scan

/-!
# Stage 1: the self-hosted compiler, as a `Stmt`

Algorithm (all loops, no recursion, no calls):

1. `scan` the whole input at `IN`: its length `L` and the output size `N`.
2. Copy the input to scratch `B = IN + L + OUT + 4N`, above both the input and
   the output, so writing the output can never clobber unread input.
3. Worklist loop over a stack of 3-word items at `SB = B + L`:
   * `[0, a, a]`: compile the subtree serialized at `a`.
     - `basic`: copy its 4 encoded words.
     - `seq s t`: `scan` past `s`, push `t`, push `s`.
     - `ifz r s t`: `scan` `s` (size `ns`) and `t` (size `nt`), emit
       `bz r (nt+2)`, push `s`, push `jmp (ns+1)`, push `t`.
     - `whilenz r s`: `scan` `s`, emit `bz r (ns+2)`, push `jmp -(ns+1)`, push `s`.
     - `asm D`: copy its `4 |D|` words.
   * `[1, a, b]`: emit `[7, a, b, 0]` (a `jmp`, sign/magnitude encoded).

   Output is produced strictly left to right at `OP`, so the invariant is just
   `written ++ out(worklist) = assemble (compile s)`.

Registers: scan/copy use `1..6`; `SP=8 OP=9 SB=10 A=11 K=12 B/R=13 S1=14 NS=15
TIN=16 Y=17 D=19 Bb=20`.
-/

set_option linter.deprecated false

namespace FormLang.SelfHost.Stage1
open Isa

/-- Emit the word in register `r` at `OP` (`OP=9`, clobbers `5`). -/
def emitW (r : Nat) : Stmt := stI 9 r ⨾ li 5 1 ⨾ addI 9 9 5

/-- Push item `[k, ra, rb]` at `SP=8` (clobbers `5, 6`). -/
def push (k ra rb : Nat) : Stmt :=
  li 6 k ⨾ stI 8 6 ⨾ li 5 1 ⨾ addI 8 8 5 ⨾ stI 8 ra ⨾ addI 8 8 5 ⨾ stI 8 rb ⨾ addI 8 8 5

/-- Pop the top item into `K=12, A=11, B=13`. -/
def pop : Stmt :=
  li 5 3 ⨾ subI 8 8 5 ⨾ ldI 12 8 ⨾ li 5 1 ⨾ addI 17 8 5 ⨾ ldI 11 17 ⨾ addI 17 17 5 ⨾ ldI 13 17

def cBasic : Stmt := (li 5 1 ⨾ addI 1 11 5 ⨾ li 3 4) ⨾ copy

def cSeq : Stmt :=
  (li 5 1 ⨾ addI 1 11 5) ⨾ scan ⨾ (push 0 1 1 ⨾ li 5 1 ⨾ addI 14 11 5 ⨾ push 0 14 14)

def cIfz : Stmt :=
  (li 5 1 ⨾ addI 17 11 5 ⨾ ldI 13 17 ⨾ li 5 2 ⨾ addI 14 11 5 ⨾ li 4 0 ⨾ addI 1 14 4) ⨾ scan ⨾
  (li 4 0 ⨾ addI 15 2 4 ⨾ addI 16 1 4) ⨾ scan ⨾
  (li 4 6 ⨾ emitW 4 ⨾ emitW 13 ⨾ li 4 0 ⨾ emitW 4 ⨾ li 5 2 ⨾ addI 4 2 5 ⨾ emitW 4 ⨾
   push 0 14 14 ⨾ li 5 1 ⨾ addI 15 15 5 ⨾ li 4 0 ⨾ push 1 4 15 ⨾ push 0 16 16)

def cWhile : Stmt :=
  (li 5 1 ⨾ addI 17 11 5 ⨾ ldI 13 17 ⨾ li 5 2 ⨾ addI 14 11 5 ⨾ li 4 0 ⨾ addI 1 14 4) ⨾ scan ⨾
  (li 4 6 ⨾ emitW 4 ⨾ emitW 13 ⨾ li 4 0 ⨾ emitW 4 ⨾ li 5 2 ⨾ addI 4 2 5 ⨾ emitW 4 ⨾
   li 5 1 ⨾ addI 15 2 5 ⨾ li 4 1 ⨾ push 1 4 15 ⨾ push 0 14 14)

def cAsm : Stmt :=
  (li 5 1 ⨾ addI 17 11 5 ⨾ ldI 3 17 ⨾ addI 3 3 3 ⨾ addI 3 3 3 ⨾ li 5 2 ⨾ addI 1 11 5) ⨾ copy

/-- Dispatch on the tag at `A`. -/
def cComp : Stmt :=
  ldI 4 11 ⨾
  .ifz 4 cBasic (li 5 1 ⨾ subI 4 4 5 ⨾
   .ifz 4 cSeq (subI 4 4 5 ⨾
    .ifz 4 cIfz (subI 4 4 5 ⨾
     .ifz 4 cWhile cAsm)))

def cJmp : Stmt := li 4 7 ⨾ emitW 4 ⨾ emitW 11 ⨾ emitW 13 ⨾ li 4 0 ⨾ emitW 4

def mainBody : Stmt := pop ⨾ .ifz 12 cComp cJmp ⨾ subI 19 8 10

/-- **The stage-1 compiler.** -/
def stage1 : Stmt :=
  li 1 IN ⨾ scan ⨾
  (li 5 OUT ⨾ addI 20 1 5 ⨾ addI 6 2 2 ⨾ addI 6 6 6 ⨾ addI 20 20 6 ⨾
   li 5 IN ⨾ subI 3 1 5 ⨾ li 1 IN ⨾ li 4 0 ⨾ addI 9 20 4) ⨾ copy ⨾
  (li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10) ⨾
  .whilenz 19 mainBody

/-- Smoke test: run stage 1 on a small program with the sound interpreter. -/
def demoSrc : Stmt :=
  .seq (.basic (.li 3 7))
    (.ifz 3 (.whilenz 4 (.basic (.add 1 1 2))) (.asm [.basic (.sub 2 2 1), .jmp 1]))

def demoRun : Option (List Nat) :=
  let img := ser demoSrc
  let st0 : MSt := ⟨fun _ => 0, fun a => if IN ≤ a ∧ a < IN + img.length then img[a - IN]! else 0⟩
  (exec 100000 stage1 st0).map fun (st, _) =>
    (List.range (assemble (compile demoSrc)).length).map fun i => st.mem (OUT + i)

#guard demoRun == some (assemble (compile demoSrc))

end FormLang.SelfHost.Stage1
