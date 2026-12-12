import FormLang.Isa

/-!
# x86-64 backend: `Isa.Instr` to x86-64 machine code in a relocatable ELF `.o`

Gap G1/G2 of the framekernel co-development log. The lowering targets a small
x86-64 subset `XInstr`. `X64Proof` gives it a semantics in which the data
instructions *are* `X86.step` of the existing `X86` model (`mov`, `add`, `ld`,
`st`, on its `MSt`), extended with the register, flag and control instructions
that model lacks, and proves the lowering correct with exact retired-instruction
count. `X64Abi` proves the SysV wrapper preserves callee-saved registers, `rsp`
and the return address.

Supported Isa subset: `li`, `add`, `sub`, `ld`, `st`, `ldw`, `stw`, `bz`, `jmp`.
`fence` lowers to `mfence` for memory ordering only, not TLB invalidation.

## Machine model mapping

* Isa registers with an x86 home (`homeO`): 0..5 → `rdi rsi rdx rcx r8 r9` (the SysV
  argument registers, in order), 16..21 → `rax r10 r11 rbx rbp r12`. Others are
  rejected. `r15` holds the base `gp` of Isa memory, `r14` and `r13` are lowering
  scratch, `rsp` is never touched by the body.
* Isa word `a` is the 8-byte quadword at virtual address `gp + 8 a`. Sub-word
  accesses (`ldw`/`stw`) take a byte address `x`: virtual address `gp + x`, byte
  `x % 8` of word `x / 8`.
* Isa `add` is unbounded, lowered to `lea` (wraps at `2^64`); the proof carries the
  side condition that no sum reaches `2^64`. Isa `sub` truncates at 0, lowered exactly
  with `sub`/`cmovb`.

| Isa        | x86-64                                                       | count |
|------------|--------------------------------------------------------------|-------|
| `li rd n`  | `movabs rd, n`                                               | 1 |
| `add`      | `lea rd, [ra + rb]`                                          | 1 |
| `sub`      | `mov r14,ra; xor r13d,r13d; sub r14,rb; cmovb r14,r13; mov rd,r14` | 5 |
| `ld`       | `lea r14, [r15 + ra*8]; mov rd, [r14]`                       | 2 |
| `st`       | `lea r14, [r15 + ra*8]; mov [r14], rs`                       | 2 |
| `bz r d`   | `test r, r; jz rel32`                                        | 2 |
| `ldw k`    | `lea r14, [r15 + ra]; movzx rd, byte/word [r14]` or `mov rd32, [r14]` | 2 |
| `stw k`    | `lea r14, [r15 + ra]; mov [r14], rs8/rs16/rs32`              | 2 |
| `jmp d`    | `jmp rel32`                                                  | 1 |

Abstract branch offsets count instructions; `encodeAll` converts them to byte
displacements. `X64Enc.encodeAll_dec` proves the bytes decode, under an SDM-based
decoder, to exactly the lowered instructions with branches landing on their
targets; `scripts/x64-dec.sh` checks that decoder against `objdump`.
-/

namespace FormLang.Backend.X64
open Isa

inductive XInstr where
  | movI (rd n : Nat)
  | lea (rd a b : Nat)
  /-- `lea rd, [b + i*8]` -/
  | leaS (rd b i : Nat)
  /-- `mov rd, [ra]` -/
  | ld (rd ra : Nat)
  /-- `mov [ra], rs` -/
  | st (ra rs : Nat)
  | movR (rd rs : Nat)
  /-- `xor rd32, rd32` -/
  | zero (rd : Nat)
  | subR (rd rs : Nat)
  | cmovb (rd rs : Nat)
  /-- `test r, r` -/
  | test (r : Nat)
  | jz (o : Int)
  | jmp (o : Int)
  | push (r : Nat)
  | pop (r : Nat)
  | ret
  | mfence
  /-- Zero-extending `k`-byte load `rd ← [ra]`, `k ∈ {1, 2, 4}`
  (`movzx r64, m8`, `movzx r64, m16`, `mov r32, m32`). -/
  | ldz (k rd ra : Nat)
  /-- Store the low `k` bytes of `rs` at `[ra]`, `k ∈ {1, 2, 4}`
  (`mov m8, r8`, `mov m16, r16`, `mov m32, r32`). -/
  | stn (k ra rs : Nat)
  deriving DecidableEq, Repr

/-! ## Registers -/

def RSP := 4
def U := 13
def T := 14
def GP := 15

def homeO : Nat → Option Nat
  | 0 => some 7 | 1 => some 6 | 2 => some 2 | 3 => some 1 | 4 => some 8 | 5 => some 9
  | 16 => some 0 | 17 => some 10 | 18 => some 11 | 19 => some 3 | 20 => some 5
  | 21 => some 12
  | _ => none

def home (r : Nat) : Except String Nat :=
  match homeO r with
  | some q => .ok q
  | none => .error s!"Isa register {r} has no x86-64 home"

/-! ## Lowering -/

def W64 : Nat := 2 ^ 64

def lowerB : Basic → Except String (List XInstr)
  | .li rd n => do
    if n ≥ W64 then throw s!"constant {n} exceeds 64 bits"
    return [.movI (← home rd) n]
  | .add rd a b => do return [.lea (← home rd) (← home a) (← home b)]
  | .sub rd a b => do
    let (d, x, y) := (← home rd, ← home a, ← home b)
    return [.movR T x, .zero U, .subR T y, .cmovb T U, .movR d T]
  | .ld rd ra => do return [.leaS T GP (← home ra), .ld (← home rd) T]
  | .st ra rs => do return [.leaS T GP (← home ra), .st T (← home rs)]
  | .fence => .ok [.mfence]
  | .ldw k rd ra => do return [.lea T GP (← home ra), .ldz k.bytes (← home rd) T]
  | .stw k ra rs => do return [.lea T GP (← home ra), .stn k.bytes T (← home rs)]

def xLen : Instr → Nat
  | .basic b => match lowerB b with | .ok l => l.length | .error _ => 0
  | .bz .. => 2
  | .jmp _ => 1

/-- x86 instruction index where Isa instruction `k` starts. -/
def start (C : List Instr) (k : Nat) : Nat := ((C.take k).map xLen).sum

def tgt (C : List Instr) (pc : Nat) (d : Int) : Except String Int :=
  let t := (pc : Int) + d
  if t < 0 ∨ t > C.length then .error s!"jump target {t} out of image at pc {pc}"
  else .ok ((start C t.toNat : Int) - start C pc)

def lowerI (C : List Instr) (pc : Nat) : Instr → Except String (List XInstr)
  | .basic b => lowerB b
  | .bz r d => do
    let q ← home r
    let o ← tgt C pc d
    return [.test q, .jz (o - 1)]
  | .jmp d => do return [.jmp (← tgt C pc d)]

/-- Lower the instructions from Isa pc `k`, followed by `tail` (what the end of the
Isa image falls into). -/
def lowerFrom (C : List Instr) (tail : List XInstr) : Nat → List Instr → Except String (List XInstr)
  | _, [] => .ok tail
  | k, i :: rest => do
    let b ← lowerI C k i
    let r ← lowerFrom C tail (k + 1) rest
    return b ++ r

def lowerA (C : List Instr) (tail : List XInstr := [.ret]) : Except String (List XInstr) :=
  lowerFrom C tail 0 C

/-! ## SysV wrapper (G2)

The callee-saved registers the body may write are `rbx rbp r12 r13 r14 r15`. The
wrapper saves all six, loads the Isa memory base into `r15`, runs the body and
restores them. Entry `rsp ≡ 8 (mod 16)` stays so (6 pushes); the body calls nothing. -/

def saved : List Nat := [3, 5, 12, 13, 14, 15]

def pro (base : Nat) : List XInstr := saved.map .push ++ [.movI GP base]
def epi : List XInstr := saved.reverse.map .pop

def fnCode (C : List Instr) (base : Nat) : Except String (List XInstr) := do
  if base ≥ W64 then throw "base exceeds 64 bits"
  return pro base ++ (← lowerA C (epi ++ [.ret]))

/-! ## Byte encoding (proved against an SDM decoder in `X64Enc`) -/

def le (n w : Nat) : List UInt8 := (List.range w).map fun i => ((n >>> (8 * i)) % 256).toUInt8
def leI (v : Int) (w : Nat) : List UInt8 := le (v % (2 ^ (8 * w) : Int)).toNat w

def rex (w r x b : Nat) : UInt8 :=
  (0x40 + 8 * w + 4 * (r / 8) + 2 * (x / 8) + b / 8).toUInt8
def modrm (md reg rm : Nat) : UInt8 := (64 * md + 8 * (reg % 8) + rm % 8).toUInt8

/-- `op reg, rm` with both register operands. -/
def rr (w : Nat) (op : List UInt8) (reg rm : Nat) : List UInt8 :=
  [rex w reg 0 rm] ++ op ++ [modrm 3 reg rm]

/-- Memory operand `[base]`, `REX.W = w`, optional legacy prefix `pre` (`66`). -/
def memW (pre : List UInt8) (w : Nat) (op : List UInt8) (reg base : Nat) : List UInt8 :=
  pre ++ [rex w reg 0 base] ++ op ++
  (if base % 8 = 4 then [modrm 0 reg 4, 0x24]
   else if base % 8 = 5 then [modrm 1 reg 5, 0]
   else [modrm 0 reg base])

def memB (op : List UInt8) (reg base : Nat) : List UInt8 := memW [] 1 op reg base

/-- `lea reg, [base + idx * 2^sc]` -/
def leaSib (reg base idx sc : Nat) : Except String (List UInt8) :=
  if idx = 4 then .error "rsp cannot be an index" else
  let sib := (64 * sc + 8 * (idx % 8) + base % 8).toUInt8
  .ok <| [rex 1 reg idx base, 0x8D] ++
    (if base % 8 = 5 then [modrm 1 reg 4, sib, 0] else [modrm 0 reg 4, sib])

def fits32 (v : Int) : Bool := -(2 ^ 31 : Int) ≤ v && v < 2 ^ 31

def pushPop (op : Nat) (r : Nat) : List UInt8 :=
  (if r ≥ 8 then [(0x41 : UInt8)] else []) ++ [(op + r % 8).toUInt8]

/-- Encoding with the relative displacement `rel` (bytes, from the next instruction). -/
def enc (rel : Int) : XInstr → Except String (List UInt8)
  | .movI rd n => .ok ([rex 1 0 0 rd, (0xB8 + rd % 8).toUInt8] ++ le n 8)
  | .lea rd a b => leaSib rd a b 0
  | .leaS rd b i => leaSib rd b i 3
  | .ld rd ra => .ok (memB [0x8B] rd ra)
  | .st ra rs => .ok (memB [0x89] rs ra)
  | .movR rd rs => .ok (rr 1 [0x89] rs rd)
  | .zero rd => .ok ((if rd ≥ 8 then [rex 0 rd 0 rd] else []) ++ [0x31, modrm 3 rd rd])
  | .subR rd rs => .ok (rr 1 [0x29] rs rd)
  | .cmovb rd rs => .ok (rr 1 [0x0F, 0x42] rd rs)
  | .test r => .ok (rr 1 [0x85] r r)
  | .jz _ => if fits32 rel then .ok ([0x0F, 0x84] ++ leI rel 4) else .error "jz out of range"
  | .jmp _ => if fits32 rel then .ok ([0xE9] ++ leI rel 4) else .error "jmp out of range"
  | .push r => .ok (pushPop 0x50 r)
  | .pop r => .ok (pushPop 0x58 r)
  | .ret => .ok [0xC3]
  | .mfence => .ok [0x0F, 0xAE, 0xF0]
  | .ldz 1 rd ra => .ok (memB [0x0F, 0xB6] rd ra)
  | .ldz 2 rd ra => .ok (memB [0x0F, 0xB7] rd ra)
  | .ldz 4 rd ra => .ok (memW [] 0 [0x8B] rd ra)
  | .ldz _ _ _ => .error "load width"
  | .stn 1 ra rs => .ok (memW [] 0 [0x88] rs ra)
  | .stn 2 ra rs => .ok (memW [0x66] 0 [0x89] rs ra)
  | .stn 4 ra rs => .ok (memW [] 0 [0x89] rs ra)
  | .stn _ _ _ => .error "store width"

/-- Byte length (independent of displacements). -/
def blen (i : XInstr) : Nat := match enc 0 i with | .ok b => b.length | .error _ => 0

/-- Byte offset of instruction `k`. -/
def bpos (P : List XInstr) (k : Nat) : Nat := ((P.take k).map blen).sum

/-- Byte displacement of the branch at `k` (to the start of instruction `k + o`,
from the end of instruction `k`). -/
def relAt (P : List XInstr) (k : Nat) : XInstr → Int
  | .jz o | .jmp o => (bpos P (k + o).toNat : Int) - bpos P (k + 1)
  | _ => 0

/-- Branch targets lie in `[0, |P|]`. -/
def brOk (P : List XInstr) (k : Nat) : XInstr → Bool
  | .jz o | .jmp o => decide (0 ≤ (k : Int) + o ∧ (k : Int) + o ≤ P.length)
  | _ => true

def encFrom (P : List XInstr) : Nat → List XInstr → Except String (List UInt8)
  | _, [] => .ok []
  | k, i :: rest => do
    if !brOk P k i then throw s!"branch at {k} out of image"
    let b ← enc (relAt P k i) i
    let r ← encFrom P (k + 1) rest
    return b ++ r

def encodeAll (P : List XInstr) : Except String ByteArray := do
  return ⟨(← encFrom P 0 P).toArray⟩

/-- Byte offset of x86 instruction `k` in `encodeAll P`. -/
def bytePos (P : List XInstr) (k : Nat) : Nat := ((P.map blen).take k).sum

/-! ## Exception fixup table (G6)

A fixup entry `(f, l, w)` says: a page fault raised by x86 instruction `f` (a user access,
`w` = it is a write) resumes at instruction `l` with the state at the fault. In the `.o`
it is a 12-byte `__ex_table` entry in the Linux relative format
`{ int32 insn; int32 fixup; int32 write; }`: `insn` and `fixup` are filled by two
`R_X86_64_PC32` relocations against `.text` (target minus the field's own address), so
the entry survives linking at any address. It maps 1:1 onto the kernel's
`FaultSite { fault_ip, recovery_ip, write }` (`crates/hal/src/pt_core.rs`). -/

structure Fixup where
  insn : Nat
  land : Nat
  write : Bool
  deriving DecidableEq, Repr

/-- Entries in bytes: `(insn offset, landing offset, write)`. Rejects out-of-image
indices and an entry whose landing equals its faulting instruction. -/
def exBytes (P : List XInstr) (T : List Fixup) : Except String (List (Nat × Nat × Bool)) :=
  T.mapM fun e =>
    if e.insn ≥ P.length ∨ e.land ≥ P.length ∨ e.insn = e.land then
      .error s!"bad fixup entry {e.insn} -> {e.land}"
    else .ok (bytePos P e.insn, bytePos P e.land, e.write)

/-! ## Relocatable ELF64 object (x86-64, `ET_REL`)

Sections: null, `.text`, `__ex_table`, `.rela__ex_table`, `.symtab`, `.strtab`,
`.shstrtab`, `.note.GNU-stack`. Symbols: null, the `.text` section symbol (local, the
target of the fixup relocations), one global `STT_FUNC` at `.text+0`. The code is
position independent (relative branches only, `movabs` constants); the only
relocations are the fixup-table ones. -/

def pad8 (l : List UInt8) : List UInt8 := l ++ List.replicate ((8 - l.length % 8) % 8) 0

def shdr (name type flags addr off size link info align entsize : Nat) : List UInt8 :=
  le name 4 ++ le type 4 ++ le flags 8 ++ le addr 8 ++ le off 8 ++ le size 8 ++
  le link 4 ++ le info 4 ++ le align 8 ++ le entsize 8

/-- `__ex_table` contents: relative fields are 0, filled by relocation. -/
def exSec (E : List (Nat × Nat × Bool)) : List UInt8 :=
  E.flatMap fun (_, _, w) => le 0 4 ++ le 0 4 ++ le (if w then 1 else 0) 4

/-- `Elf64_Rela` entries: `R_X86_64_PC32` (2) against symbol 1 (`.text`), addend = target. -/
def exRela (E : List (Nat × Nat × Bool)) : List UInt8 :=
  (E.zipIdx.flatMap fun ((i, l, _), k) =>
    [(12 * k, i), (12 * k + 4, l)]).flatMap fun (off, tgt) =>
      le off 8 ++ le (1 * 2 ^ 32 + 2) 8 ++ le tgt 8

def elfObj (sym : String) (code : ByteArray) (E : List (Nat × Nat × Bool) := []) : ByteArray :=
  let text := pad8 code.toList
  let ex := pad8 (exSec E)
  let rela := exRela E
  let strtab := [0] ++ sym.toUTF8.toList ++ [0]
  let shnames := ["", ".text", "__ex_table", ".rela__ex_table", ".symtab", ".strtab",
    ".shstrtab", ".note.GNU-stack"]
  let shstr := shnames.flatMap (fun s => s.toUTF8.toList ++ [(0 : UInt8)])
  let nameOff (k : Nat) : Nat := ((shnames.take k).map (·.utf8ByteSize + 1)).sum
  let symtab := List.replicate 24 (0 : UInt8) ++
    (le 0 4 ++ [0x03, 0] ++ le 1 2 ++ le 0 8 ++ le 0 8) ++
    (le 1 4 ++ [0x12, 0] ++ le 1 2 ++ le 0 8 ++ le code.size 8)
  let oText := 64
  let oEx := oText + text.length
  let oRela := oEx + ex.length
  let oSym := oRela + rela.length
  let oStr := oSym + symtab.length
  let oShs := oStr + strtab.length
  let body := pad8 (text ++ ex ++ rela ++ symtab ++ strtab ++ shstr)
  let oSh := 64 + body.length
  let hdr := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0].map (·.toUInt8) ++ le 0 8 ++
    le 1 2 ++ le 0x3E 2 ++ le 1 4 ++ le 0 8 ++ le 0 8 ++ le oSh 8 ++ le 0 4 ++
    le 64 2 ++ le 0 2 ++ le 0 2 ++ le 64 2 ++ le 8 2 ++ le 6 2
  let shs := shdr 0 0 0 0 0 0 0 0 0 0 ++
    shdr (nameOff 1) 1 6 0 oText code.size 0 0 16 0 ++
    shdr (nameOff 2) 1 2 0 oEx (12 * E.length) 0 0 4 12 ++
    shdr (nameOff 3) 4 0x40 0 oRela rela.length 4 2 8 24 ++
    shdr (nameOff 4) 2 0 0 oSym symtab.length 5 2 8 24 ++
    shdr (nameOff 5) 3 0 0 oStr strtab.length 0 0 1 0 ++
    shdr (nameOff 6) 3 0 0 oShs shstr.length 0 0 1 0 ++
    shdr (nameOff 7) 1 0 0 oSh 0 0 0 1 0
  ⟨(hdr ++ body ++ shs).toArray⟩

def object (sym : String) (C : List Instr) (base : Nat := 0) : Except String ByteArray := do
  return elfObj sym (← encodeAll (← fnCode C base))

/-- Object of a hand-written leaf `P` (already SysV: touches only caller-saved registers,
never `rsp`) with fixup table `T`. -/
def objectLeaf (sym : String) (P : List XInstr) (T : List Fixup) : Except String ByteArray := do
  return elfObj sym (← encodeAll P) (← exBytes P T)

/-! ## `copy_from_user` leaf (G6)

`uint64_t form_copy_from_user(uint64_t *dst, const uint64_t *src_user, uint64_t n)`
copies `n` quadwords and returns the number **not** copied (0 on success), like
Linux `raw_copy_from_user` at quadword granularity. Only the user load (index 4) can
fault; its fixup lands on index 10, which returns the remaining count in `rax`.
Caller-saved registers only (`rax rdx rsi rdi r8 r9`), so no wrapper is needed.

```
 0: mov r8, 8        5: mov [rdi], rax     10: mov rax, rdx   ; fixup landing
 1: mov r9, 1        6: lea rsi, [rsi+r8]  11: ret
 2: test rdx, rdx    7: lea rdi, [rdi+r8]
 3: jz 10            8: sub rdx, r9
 4: mov rax, [rsi]   9: jmp 2              ; 4 = user load, may fault
``` -/
def ucCode : List XInstr :=
  [.movI 8 8, .movI 9 1, .test 2, .jz 7, .ld 0 6, .st 7 0, .lea 6 6 8, .lea 7 7 8,
   .subR 2 9, .jmp (-7), .movR 0 2, .ret]

def ucTable : List Fixup := [⟨4, 10, false⟩]

end FormLang.Backend.X64
