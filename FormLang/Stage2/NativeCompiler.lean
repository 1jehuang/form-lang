import FormLang.Stage2.NativeFormat

/-!
# Dynamic Form-word to native RV64 translation in Sys

The input is `Isa.assemble` (four natural words per instruction), not source AST
serialization. ABI: r1 input cursor, r2 output cursor, r10 record count. r12 is
zero on success and one on unsupported/noncanonical input. Memory addresses are
word addresses. Output cells contain one 32-bit RV64 instruction apiece.

This stage supports register homes 0..26, short constants 0..2047, add, truncated
sub, doubleword load/store and fence. Branch relocation and arbitrary 64-bit
constant materialisation are intentionally not claimed here.
-/

namespace FormLang.Stage2.NativeCompiler
open Isa NativeEncoding SysCodegen

private def li (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def load (d a : Nat) := setLoad (Sys.arg d) (Sys.arg a)
private def branch (r : Nat) := Sys.ifZero (Sys.arg r)
local infixr:30 " >>> " => thenBlock

/-- Format bits and references to runtime operands, never a compiler byte image. -/
abbrev Chunk := Nat × List Field

def addChunks : List Chunk := [(0x33, [(4,7,5), (5,15,5), (6,20,5)])]
def liChunks : List Chunk := [(0x13, [(4,7,5), (5,20,0)])]
def subChunks : List Chunk :=
  [(0x3233, [(5,15,5), (6,20,5)]),
   (0x40000033, [(4,7,5), (5,15,5), (6,20,5)]),
   (0xfff20213, []),
   (0x407033, [(4,7,5), (4,15,5)])]
def ldChunks : List Chunk :=
  [(0x301213, [(5,15,5)]), (0x320233, []), (0x23003, [(4,7,5)])]
def stChunks : List Chunk :=
  [(0x301213, [(4,15,5)]), (0x320233, []), (0x23023, [(5,20,5)])]
def fenceChunks : List Chunk := [(0x12000073, [])]

/-- The native instruction words described by runtime operands in `st`. -/
def encoded (st : MSt) : List Chunk → List Nat
  | [] => []
  | (base, fs) :: cs => (base + value st fs) :: encoded st cs

/-- Emit one runtime-constructed word, and advance the output cursor. -/
def emitChunk (c : Chunk) : Sys.Sys Unit :=
  word c.1 c.2 >>> Sys.store (Sys.arg 2) (Sys.arg 7) >>> li 9 1 >>> add 2 2 9

def emitChunks : List Chunk → Sys.Sys Unit
  | [] => Sys.emit .skip
  | c :: cs => emitChunk c >>> emitChunks cs

/-- Reject the current record and stop before reading any further records. -/
def reject : Sys.Sys Unit := li 12 1 >>> li 10 0

/-- Accept precisely `register[r] ≤ limit`, using truncated subtraction. -/
def bounded (r limit : Nat) (yes : Sys.Sys Unit) : Sys.Sys Unit :=
  li 9 (limit + 1) >>> sub 8 9 r >>> branch 8 reject yes

def canonical (r : Nat) (yes : Sys.Sys Unit) : Sys.Sys Unit := branch r yes reject

def threeRegs (cs : List Chunk) : Sys.Sys Unit :=
  bounded 4 26 (bounded 5 26 (bounded 6 26 (emitChunks cs)))
def twoRegs (cs : List Chunk) : Sys.Sys Unit :=
  bounded 4 26 (bounded 5 26 (canonical 6 (emitChunks cs)))

/-- Dispatch on the opcode loaded from serialized input, not a Lean opcode. -/
def dispatch : Sys.Sys Unit :=
  branch 3 (bounded 4 26 (bounded 5 2047 (canonical 6 (emitChunks liChunks))))
    (li 9 1 >>> sub 3 3 9 >>>
     branch 3 (threeRegs addChunks)
      (sub 3 3 9 >>> branch 3 (threeRegs subChunks)
       (sub 3 3 9 >>> branch 3 (twoRegs ldChunks)
        (sub 3 3 9 >>> branch 3 (twoRegs stChunks)
         (sub 3 3 9 >>> branch 3
          (canonical 4 (canonical 5 (canonical 6 (emitChunks fenceChunks)))) reject)))))

/-- Read a complete four-word record. -/
def readRecord : Sys.Sys Unit :=
  li 9 1 >>> load 3 1 >>> add 1 1 9 >>>
  load 4 1 >>> add 1 1 9 >>> load 5 1 >>> add 1 1 9 >>> load 6 1 >>> add 1 1 9

/-- Translate a counted image. Successful output includes the native halting ecall.
On error the output is a partial prefix and must not be executed. -/
def codegen : Sys.Sys Unit :=
  li 12 0 >>>
  Sys.whileNz (Sys.arg 10)
    (readRecord >>> dispatch >>> li 9 1 >>> sub 10 10 9) >>>
  branch 12 (emitChunks [(0x73, [])]) (Sys.emit .skip)

/-- Explicit admission predicate for a single supported source instruction. -/
def Supported : Instr → Prop
  | .basic (.li d n) => d ≤ 26 ∧ n < 2048
  | .basic (.add d a b) | .basic (.sub d a b) => d ≤ 26 ∧ a ≤ 26 ∧ b ≤ 26
  | .basic (.ld d a) | .basic (.st d a) => d ≤ 26 ∧ a ≤ 26
  | .basic .fence => True
  | _ => False

/-- Instruction-to-template selection is the specification, not the runtime dispatch. -/
def chunks : Instr → List Chunk
  | .basic (.li ..) => liChunks
  | .basic (.add ..) => addChunks
  | .basic (.sub ..) => subChunks
  | .basic (.ld ..) => ldChunks
  | .basic (.st ..) => stChunks
  | .basic .fence => fenceChunks
  | _ => []

/-- State of the operand registers after a serialized record has been read. -/
def operands (i : Instr) : MSt :=
  ⟨fun r => if r = 4 then (encode i)[1]! else
    if r = 5 then (encode i)[2]! else if r = 6 then (encode i)[3]! else 0,
   fun _ => 0⟩

end FormLang.Stage2.NativeCompiler
