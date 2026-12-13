import FormLang.Experiments.Levenshtein

/- Experimental vector extension. Keep these programs distinct from scalar
   Isa.Instr: vector addition wraps per lane, not Nat addition. The ABI is a
   byte stream (or two of equal length), a 256-vector lookup table, a carry
   cursor and an output buffer. Each vector contains four 64-bit lanes. -/
namespace FormLang.Levenshtein.Simd
open FormLang.Sys

abbrev Reg := Fin 16
inductive Bin where
  | band | bor | bxor | andNot | plus

def Bin.eval : Bin → UInt64 → UInt64 → UInt64
  | .band => (· &&& ·)
  | .bor => (· ||| ·)
  | .bxor => (· ^^^ ·)
  | .andNot => fun a b => (~~~a) &&& b
  | .plus => (· + ·)

inductive Op where
  | ones (d : Reg)
  | mov (d a : Reg)
  | bin (f : Bin) (d a b : Reg)
  | shr (d a : Reg) (bits : Fin 64)
  | lookup (d : Reg) (second : Bool) -- consume a byte and index the table
  | readCarry (d : Reg) (slot : Fin 2)
  | writeCarry (slot : Fin 2) (a : Reg)
  | advance
  | output (slot : Fin 4) (a : Reg)

structure Loop where
  init : List Op
  body : List Op
  finish : List Op

/-- Extend the Sys staging monad with a typed instruction buffer. Sys.fresh
    allocates the temporary vector registers. Persistent registers are reserved. -/
abbrev Builder := StateT (Array Op) Sys

def putOp (o : Op) : Builder Unit := modify (·.push o)

def temp : Builder Reg := do
  let r ← liftM (Sys.fresh)
  if h : r.reg < 9 then return ⟨r.reg, by omega⟩
  else panic! "SIMD temporary overlaps a persistent register"

def build (p : Builder Unit) : List Op :=
  ((p.run #[]).run ⟨2, .asm []⟩).1.2.toList

def assign (d : Reg) (f : Bin) (a b : Reg) := putOp (.bin f d a b)

def mask (d a b c : Reg) : Builder Unit := do
  assign d .bxor a 15
  assign d .andNot b d
  assign d .bor d c

def sysStep (first last second : Bool) : Builder Unit := do
  let pv : Reg := if second then 9 else 0
  let mv : Reg := if second then 10 else 1
  let eq ← temp
  let xv ← temp
  let xh ← temp
  let mh ← temp
  let ph ← temp
  putOp (.lookup eq second)
  assign xv .bor eq mv
  unless first do
    putOp (.readCarry 14 0)
    putOp (.readCarry 13 1)
    putOp (.shr 14 14 63)
    putOp (.shr 13 13 63)
    assign eq .bor eq 13
  assign mh .band eq pv
  assign ph .bor pv eq
  assign xh .plus mh pv
  if last then
    assign mh .andNot eq pv
    assign ph .bor ph xh
    assign mh .bxor mh xh
    assign ph .andNot mv ph
    assign ph .plus ph ph
  else
    assign ph .bor ph xh
    assign xh .andNot xh pv
    assign ph .andNot mv ph
    assign mh .bor mh xh
    -- Only the high bit of each raw scratch lane survives the next read.
    putOp (.writeCarry 0 ph)
    putOp (.writeCarry 1 mh)
    assign ph .plus ph ph
    assign mh .plus mh mh
  unless first do
    assign ph .bor ph 14
    assign mh .bor mh 13
  assign mv .andNot ph xv
  assign pv .andNot mh xv
  assign pv .andNot pv ph
  unless first && last do putOp .advance

def sysLoop (paired first last : Bool) : Loop where
  init := build do
    putOp (.ones 15)
    putOp (.mov 0 15)
    assign 1 .bxor 1 1
    putOp (.shr 14 15 63)
    if paired then
      putOp (.mov 9 0)
      putOp (.mov 10 1)
  body := build (sysStep first last false) ++
    (if paired then build (sysStep first last true) else [])
  finish := build do
    putOp (.output 0 0)
    putOp (.output 1 1)
    if paired then
      putOp (.output 2 9)
      putOp (.output 3 10)

/-- Register-level alternative to the Sys builder. No native mnemonics. -/
scoped syntax "asm!" "simd" "{" (term ";")* "}" : term
macro_rules
  | `(asm! simd { $[$ops:term;]* }) => `(([$[$ops],*] : List Op))

def asmStep (first last second : Bool) : List Op :=
  let p : Reg := if second then 9 else 0
  let m : Reg := if second then 10 else 1
  asm! simd { .lookup 2 second; .bin .bor 3 2 m; } ++
  (if first then [] else asm! simd {
    .readCarry 14 0; .readCarry 13 1; .shr 14 14 63; .shr 13 13 63; .bin .bor 2 2 13;
  }) ++
  asm! simd {
    .bin .band 5 2 p; .bin .bor 6 p 2; .bin .plus 4 5 p;
  } ++ (if last then asm! simd {
    .bin .andNot 5 2 p; .bin .bor 6 6 4; .bin .bxor 5 5 4;
    .bin .andNot 6 m 6; .bin .plus 6 6 6;
  } else asm! simd {
    .bin .bor 6 6 4; .bin .andNot 4 4 p; .bin .andNot 6 m 6; .bin .bor 5 5 4;
    .writeCarry 0 6; .writeCarry 1 5;
    .bin .plus 6 6 6; .bin .plus 5 5 5;
  }) ++
  (if first then [] else asm! simd { .bin .bor 6 6 14; .bin .bor 5 5 13; }) ++
  asm! simd { .bin .andNot m 6 3; .bin .andNot p 5 3; .bin .andNot p p 6; } ++
  (if first && last then [] else asm! simd { .advance; })

def asmLoop (paired first last : Bool) : Loop where
  init := asm! simd { .ones 15; .mov 0 15; .bin .bxor 1 1 1; .shr 14 15 63; } ++
    (if paired then asm! simd { .mov 9 0; .mov 10 1; } else [])
  body := asmStep first last false ++ (if paired then asmStep first last true else [])
  finish := asm! simd { .output 0 0; .output 1 1; } ++
    (if paired then asm! simd { .output 2 9; .output 3 10; } else [])

private theorem same_step (first last second : Bool) :
    build (sysStep first last second) = asmStep first last second := by
  cases first <;> cases last <;> cases second <;> rfl

theorem same_vector_code (paired first last : Bool) :
    sysLoop paired first last = asmLoop paired first last := by
  simp only [sysLoop, asmLoop, same_step]
  cases paired <;> rfl

end FormLang.Levenshtein.Simd

namespace FormLang.Levenshtein.Simd

/-- Target-independent semantics for a valid caller-provided buffer layout.
    Indices into carry/output are in vectors, not bytes. -/
abbrev Vec := Fin 4 → UInt64
structure State where
  regs : Reg → Vec
  text : Bool → Nat → UInt8
  cursor : Bool → Nat
  table : UInt8 → Vec
  carry : Nat → Vec
  offset : Nat
  result : Fin 4 → Vec

def State.write (s : State) (d : Reg) (v : Vec) : State :=
  {s with regs := fun r => if r = d then v else s.regs r}

def execOp (s : State) : Op → State
  | .ones d => s.write d (fun _ => ~~~(0 : UInt64))
  | .mov d a => s.write d (s.regs a)
  | .bin f d a b => s.write d (fun i => f.eval (s.regs a i) (s.regs b i))
  | .shr d a k => s.write d (fun i => s.regs a i >>> k.val.toUInt64)
  | .lookup d stream =>
    {s.write d (s.table (s.text stream (s.cursor stream))) with
      cursor := fun t => s.cursor t + if t = stream then 1 else 0}
  | .readCarry d k => s.write d (s.carry (s.offset + k.val))
  | .writeCarry k a => {s with carry := fun i =>
      if i = s.offset + k.val then s.regs a else s.carry i}
  | .advance => {s with offset := s.offset + 2}
  | .output k a => {s with result := fun i => if i = k then s.regs a else s.result i}

def Loop.eval (p : Loop) (n : Nat) (s : State) : State :=
  let start := p.init.foldl execOp s
  let stop := Nat.repeat (fun t => p.body.foldl execOp t) n start
  p.finish.foldl execOp stop

private def mnemonic : Bin → String
  | .band => "vpand" | .bor => "vpor" | .andNot => "vpandn"
  | .bxor => "vpxor" | .plus => "vpaddq"

private def mem (base : String) (slot : Nat) :=
  if slot == 0 then s!"[{base}]" else s!"[{base}+{32*slot}]"

def lower : Op → String
  | .ones d => s!"vpcmpeqd ymm{d}, ymm{d}, ymm{d}\n"
  | .mov d a => s!"vmovdqa ymm{d}, ymm{a}\n"
  | .bin f d a b => s!"{mnemonic f} ymm{d}, ymm{a}, ymm{b}\n"
  | .shr d a k => s!"vpsrlq ymm{d}, ymm{a}, {k}\n"
  | .lookup d second =>
    let ptr := if second then "r9" else "rdi"
    s!"movzx eax, byte ptr [{ptr}]\ninc {ptr}\nshl eax, 5\nvmovdqu ymm{d}, [rdx+rax]\n"
  | .readCarry d k => s!"vmovdqu ymm{d}, {mem "rcx" k.val}\n"
  | .writeCarry k a => s!"vmovdqu {mem "rcx" k.val}, ymm{a}\n"
  | .advance => "lea rcx, [rcx+64]\n"
  | .output k a => s!"vmovdqu {mem "r8" k.val}, ymm{a}\n"

def render (name : String) (p : Loop) :=
  s!".p2align 5\n.globl {name}\n{name}:\n" ++ String.join (p.init.map lower) ++
  s!"cmp rdi, rsi\nje {name}_done\n{name}_loop:\n" ++ String.join (p.body.map lower) ++
  s!"cmp rdi, rsi\njne {name}_loop\n{name}_done:\n" ++ String.join (p.finish.map lower) ++
  "vzeroupper\nret\n"

def emit (dir : System.FilePath) : IO Unit := do
  for (tag, program) in [("sys", sysLoop), ("asm", asmLoop)] do
    let mut code := ".intel_syntax noprefix\n.text\n"
    for streams in [1,2,3,4] do
      let paired := streams > 1
      let expand := expandStreams streams
      for first in [true, false] do
        for last in [first, !first] do
          let name := tag ++ (if paired then "_pair_" else "_lev_") ++
            (if first then "first" else "next") ++ (if last then "_last" else "")
          code := code ++ expand (render name (program paired first last))
      for bits in [32,16] do
        let name := tag ++ (if paired then "_pair_" else "_lev_") ++ "first_last"
        code := code ++ expand (narrow (render name (program paired true true)) bits)
    IO.FS.writeFile (dir / (tag ++ "_simd.s")) code

end FormLang.Levenshtein.Simd
