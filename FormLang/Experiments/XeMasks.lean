import Std

/-! Xe3 native SIMD16 mask synthesis. Intel's shell owns the payload and
store. r6 is the global candidate ID. Scratch r16..r47. f0.0 is the result.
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
  | pred (op : String) (invert : Bool) (d a b : Reg)
  | mad5 (d a q : Reg)
  | cmp (cond : String) (a : Reg) (b : Src)
  | sel (d a : Reg) (b : Src)
  | set (d : Reg) (x : Nat)

open Instr

def render : Instr → String
  | pred op invert d a b =>
    let mask := if invert then "~" else ""
    s!"(f0.0) {op} (16|M0) {dst d} {mask}{arg (reg a)} {arg (reg b)}" ++ " {I@1}"
  | mad5 d a q =>
    s!"mad (16|M0) r{d.val}.0<1>:d r{a.val}.0<1;0>:d r{q.val}.0<1;0>:d -5:w" ++ " {I@1}"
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

/-- All scratch permutations stay within r16..r47. Odd strides are
    invertible modulo 32. Keep the shell's global ID in r6. -/
def layout (stride : Nat) (r : Reg) : Reg :=
  if r.val < 16 then r else ⟨16 + ((r.val - 16) * stride) % 32, by omega⟩

def mapSrc (f : Reg → Reg) : Src → Src
  | reg r => reg (f r)
  | neg r => neg (f r)
  | x => x

def rename (f : Reg → Reg) : Instr → Instr
  | alu op d a b => alu op (f d) (f a) (mapSrc f b)
  | pred op inv d a b => pred op inv (f d) (f a) (f b)
  | mad5 d a q => mad5 (f d) (f a) (f q)
  | cmp cond a b => cmp cond (f a) (mapSrc f b)
  | sel d a b => sel (f d) (f a) (mapSrc f b)
  | Instr.set d n => Instr.set (f d) n

/-- The first gate has no reversed ANDNOT. Try eliminating its unused
    temporary and choosing the other gates in reverse order. -/
def gate (baseline predicated reverse : Bool) (op a b out : Reg) :=
  let full := baseline || op != 24
  let init := [alu "and" out a (reg b)]
  let scratch := [alu "or" 35 a (reg b), alu "xor" 36 a (reg b), alu "and" 37 36 (reg b)] ++
    (if full then [alu "and" 38 36 (reg a)] else [])
  let choices := [(1, pred "or" false out a b), (2, pred "xor" false out a b),
                  (3, pred "and" true out a b)] ++
    (if full then [(4, pred "and" true out b a)] else [])
  init ++ (if predicated then [] else scratch) ++
    (if reverse then choices.reverse else choices).flatMap fun (i,instr) =>
      [cmp "eq" op (imm i), if predicated then instr else sel out (Fin.ofNat 64 (34+i)) (reg out)]

/-- ID digits (low to high): op3, input3, op2, input2, op1, y, x. -/
def variant (fused predicated reverse : Bool) (schedule stride : Nat)
    (baseline := false) : List Instr :=
  let digits := fun a q r => if fused then
    (digit a q r).take 2 ++ [mad5 r a q] else digit a q r
  let decode := digits 6 16 17 ++ digits 16 18 19 ++ digits 18 20 21 ++ digits 20 22 23 ++
    [alu "and" 24 22 (imm 3), alu "shr" 25 22 (imm 2)] ++ digits 25 26 27
  let tables : List (Reg × Reg) := [(26,28),(27,29),(23,30),(19,31)]
  let loads := tables.map fun (i,r) => lookup i r
  -- Keep each compare and its flag consumer together.
  let inputs := if schedule == 1 then
      loads.flatMap (fun ops => ops.take 1) ++ loads.flatMap (fun ops => (ops.drop 1).take 1) ++
      loads.flatMap (fun ops => ops.drop 2)
    else if schedule == 2 then loads.reverse.flatten else loads.flatten
  let applyGate := gate baseline predicated reverse
  let gates := applyGate 24 28 29 32 ++ applyGate 21 32 30 33 ++ applyGate 17 33 31 34
  let accept := [cmp "le" 26 (reg 27), sel 39 34 (imm 0), cmp "eq" 24 (imm 3),
    sel 39 34 (reg 39), alu "and" 39 39 (imm 255), cmp "eq" 39 (imm 241)]
  (decode ++ [Instr.set 40 0xfff0ccaa] ++ inputs ++ gates ++ accept).map (rename (layout stride))

def packed := variant false false false 0 1 true

/-- Selected on Arc B390: predicated ALU, fused remainder, grouped shifts. -/
def body := variant true true false 1 5

example : packed.length = 84 ∧ body.length = 65 := by decide

end FormLang.XeMasks
