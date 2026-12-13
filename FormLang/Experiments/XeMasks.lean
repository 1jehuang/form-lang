import Std

/-! Xe3 native SIMD16 mask synthesis. Intel's shell owns the payload and
store. r6 is the global candidate ID. Scratch r16..r40. f0.0 is the result.
Conservative scoreboard distances, no memory operations in the generated body. -/
namespace FormLang.XeMasks

abbrev Reg := Fin 64
inductive Src where
  | reg (r : Reg)
  | imm (x : Nat)
  | word (x : UInt16)
  | neg (r : Reg)

open Src

def arg : Src → String
  | reg r => s!"r{r.val}.0<1;1,0>:ud"
  | imm x => s!"{x}:ud"
  | word x => s!"{x}:uw"
  | neg r => s!"-r{r.val}.0<1;1,0>:d"

def dst (r : Reg) := s!"r{r.val}.0<1>:ud"

inductive Instr where
  | alu (op : String) (d a : Reg) (b : Src)
  | cmp (cond : String) (a : Reg) (b : Src)
  | sel (d a : Reg) (b : Src)
  | set (d : Reg) (x : Nat)

open Instr

def render : Instr → String
  | alu op d a b => s!"{op} (16|M0) {dst d} {arg (reg a)} {arg b}" ++ " {I@1}"
  | cmp cond a b => s!"cmp (16|M0) ({cond})f0.0 null<1>:ud {arg (reg a)} {arg b}" ++ " {I@1}"
  | sel d a b => s!"(f0.0) sel (16|M0) {dst d} {arg (reg a)} {arg b}" ++ " {F@1}"
  | Instr.set d x => s!"mov (16|M0) {dst d} {x}:ud" ++ " {I@1}"

/-- Native Intel assembly surface, expanded by Lean at generation time. -/
macro "xe!" "{" lines:(ident ident ident term:arg ";")* "}" : term => do
  let mut ops := #[]
  for line in lines do
    let op := Lean.quote line.raw[0].getId.toString
    let d : Lean.TSyntax `ident := ⟨line.raw[1]⟩
    let a : Lean.TSyntax `ident := ⟨line.raw[2]⟩
    let b : Lean.Term := ⟨line.raw[3]⟩
    ops := ops.push (← `(Instr.alu $op $d $a $b))
  `([$ops,*])

/-- divmod 5, exact for the candidate ID range. -/
def digit (a q rem : Reg) : List Instr := xe! {
  mul q a (word 52429);
  shr q q (imm 18);
  mul rem q (word 5);
  add rem a (neg rem);
}

/-- Inputs 0..3 are bytes of r40, input 4 is zero. All gates act bitwise,
    so only the final acceptance test needs to discard the high bits. -/
def lookup (idx out : Reg) : List Instr :=
  [alu "shl" out idx (imm 3), alu "shr" out 40 (reg out),
   cmp "ne" idx (imm 4), sel out out (imm 0)]

def gate (op a b out : Reg) : List Instr :=
  [alu "and" out a (reg b), alu "or" 35 a (reg b), alu "xor" 36 a (reg b),
   alu "and" 37 36 (reg b), alu "and" 38 36 (reg a)] ++
  [(1,35),(2,36),(3,37),(4,38)].flatMap fun (i,r) =>
    [cmp "eq" op (imm i), sel out r (reg out)]

/-- ID digits (low to high): op3, input3, op2, input2, op1, y, x. -/
def body : List Instr :=
  digit 6 16 17 ++ digit 16 18 19 ++ digit 18 20 21 ++ digit 20 22 23 ++
  [alu "and" 24 22 (imm 3), alu "shr" 25 22 (imm 2)] ++ digit 25 26 27 ++
  [Instr.set 40 0xfff0ccaa] ++ lookup 26 28 ++ lookup 27 29 ++ lookup 23 30 ++ lookup 19 31 ++
  gate 24 28 29 32 ++ gate 21 32 30 33 ++ gate 17 33 31 34 ++
  [cmp "le" 26 (reg 27), sel 39 34 (imm 0), cmp "eq" 24 (imm 3),
   sel 39 34 (reg 39), alu "and" 39 39 (imm 255), cmp "eq" 39 (imm 241)]

end FormLang.XeMasks
