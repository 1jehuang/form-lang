import FormLang.Machine.Proc

/-! Partial x86-64 decoder for the integer supervisor. This is independent of
instruction selection. It fetches words from the image at the *running* RIP;
no lookup in a debug/symbol/relocation table, source AST or boundary map.
Only the encodings actually modeled are executable in this machine. -/
namespace FormLang.Machine.Proc

structure Code where
  start : Nat
  limit : Nat
  byte : Nat → Nat

namespace Decode

abbrev Reader := Nat → Nat

def little (b : Reader) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b i + 256 * little b (i+1) n

def signed (b : Reader) (i size : Nat) : Word :=
  let n := little b i size
  let modulus := 256^size
  UInt64.ofNat n - if n ≥ modulus/2 then UInt64.ofNat modulus else 0

def relative (b : Reader) (pc i size : Nat) : Nat :=
  (UInt64.ofNat (pc + i + size) + signed b i size).toNat

def reg : Nat → Option Reg
  | 0 => some .ax | 1 => some .cx | 2 => some .dx | 6 => some .si
  | 7 => some .di | 8 => some .r8 | 9 => some .r9 | _ => none

def condition : Nat → Option Test
  | 2 => some .lt | 3 => some .ge | 4 => some .eq | 5 => some .ne
  | 6 => some .le | 7 => some .gt | _ => none

abbrev Parsed := Option (Decoded × Nat)

def op (x : Ins) (n : Nat) : Parsed := some (.plain x, n)
def ctl (c : Ctrl) (n : Nat) : Parsed := some (.transfer c, n)

def cond (b : Reader) (pc cc i size : Nat) : Parsed := do
  let c ← condition cc
  ctl (.jcc c (relative b pc i size)) (i+size)

/-- The only base in general loads/stores is RAX. The ModRM reg field
selects the load destination AX or store source CX (and their subregisters). -/
def memory (b : Reader) (i : Nat) (write : Bool) (w : Width) : Parsed := do
  let m := b i
  if m % 64 != (if write then 8 else 0) || m >= 192 then none else
    let size := if m < 64 then 0 else if m < 128 then 1 else 4
    let off := if size == 0 then 0 else signed b (i+1) size
    op (if write then .store w off else .load w off) (i+1+size)

/-- RBP addressing always requires a displacement. In mod=00 the same
r/m bits denote RIP-relative memory and must not be accepted here. -/
def home (b : Reader) (rexR : Nat) (write : Bool) : Parsed := do
  let m := b 2
  if m % 8 != 5 || m < 64 || m >= 192 then none else
    let r ← reg (rexR + m / 8 % 8)
    let n := if m < 128 then 1 else 4
    let off := signed b 3 n
    op (if write then .put r off else .get r off) (3+n)

def immediate (b : Reader) (rexB : Nat) : Parsed := do
  let m := b 1
  if m == 0xc7 && b 2 >= 0xc0 && b 2 < 0xc8 then
    let r ← reg (rexB + (b 2 - 0xc0))
    op (.mov r (signed b 3 4)) 7
  else if 0xb8 <= m && m < 0xc0 then
    let r ← reg (rexB + (m - 0xb8))
    op (.mov r (UInt64.ofNat (little b 2 8))) 10
  else none

def wide (b : Reader) (pc : Nat) : Parsed :=
  let m := b 2
  match b 1 with
  | 0x89 =>
    if m == 0xe5 then op .movBP 3 else if m == 0xd0 then op .fromDX 3
    else if m % 8 == 5 then home b 0 true else memory b 2 true .q
  | 0x8b => if m % 8 == 5 then home b 0 false else memory b 2 false .q
  | 0x8d => if m == 5 then op (.lea (relative b pc 3 4)) 7 else none
  | 0x83 => if m == 0xec then op (.alloc (signed b 3 1)) 4 else none
  | 0x81 => if m == 0xec then op (.alloc (signed b 3 4)) 7 else none
  | 0x01 => if m == 0xc8 then op .add 3 else none
  | 0x29 => if m == 0xc8 then op .sub 3 else none
  | 0x21 => if m == 0xc8 then op .band 3 else none
  | 0x09 => if m == 0xc8 then op .bor 3 else none
  | 0x31 => if m == 0xc8 then op .bxor 3 else none
  | 0x39 => if m == 0xc8 then op .cmp 3 else none
  | 0xd3 => if m == 0xe0 then op .shl 3 else if m == 0xe8 then op .shr 3 else none
  | 0xf7 => if m == 0xf1 then op .div 3 else none
  | 0x0f =>
    match m with
    | 0x42 => if b 3 == 0xc2 then op .cmovB 4 else none
    | 0xaf => if b 3 == 0xc1 then op .mul 4 else none
    | 0xb6 => memory b 3 false .b
    | 0xb7 => memory b 3 false .half
    | _ => none
  | _ => immediate b 0

def parse (b : Reader) (pc : Nat) : Parsed :=
  match b 0 with
  | 0x55 => op .pushBP 1
  | 0x48 => wide b pc
  | 0x49 => immediate b 8
  | 0x4c =>
    if b 1 == 0x89 then home b 8 true else if b 1 == 0x8b then home b 8 false else none
  | 0xc9 => op .leave 1
  | 0xc3 => ctl .ret 1
  | 0x31 => if b 1 == 0xd2 then op .clearDX 2 else none
  | 0x8b => memory b 1 false .d
  | 0x88 => memory b 1 true .b
  | 0x66 => if b 1 == 0x89 then memory b 2 true .half else none
  | 0x89 => memory b 1 true .d
  | 0xe8 => ctl (.call (relative b pc 1 4)) 5
  | 0xe9 => ctl (.jmp (relative b pc 1 4)) 5
  | 0xeb => ctl (.jmp (relative b pc 1 1)) 2
  | 0x0f => if 0x80 <= b 1 && b 1 < 0x90 then cond b pc (b 1 - 0x80) 2 4 else none
  | x => if 0x70 <= x && x < 0x80 then cond b pc (x - 0x70) 1 1 else none

end Decode

/-- Mask beyond the authenticated executable mapping. A truncated instruction
cannot use the zero padding as part of an immediate or displacement. -/
def Code.fetch (code : Code) (pc : Nat) : Option (Decoded × Nat) := do
  let (ins, len) ← Decode.parse (fun i => if pc+i < code.limit then code.byte (pc+i) else 0) pc
  if code.start ≤ pc ∧ 0 < len ∧ len ≤ 15 ∧ pc + len ≤ code.limit then
    some (ins, pc + len)
  else none

theorem Code.bounded {code : Code} {p i q} (h : code.fetch p = some (i,q)) :
    code.start ≤ p ∧ p < q ∧ q ≤ p + 15 ∧ q ≤ code.limit := by
  simp only [Code.fetch, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨j,l⟩,_,h⟩
  change (if code.start ≤ p ∧ 0 < l ∧ l ≤ 15 ∧ p + l ≤ code.limit then
    some (j, p+l) else none) = some (i,q) at h
  split at h
  · cases h; omega
  · contradiction

def tick (code : Code) (p : Nat) (t : CPU) : Option (Nat × CPU) := do
  let (i,next) ← code.fetch p
  match i with
  | .plain x => return (next, ← x.exec t)
  | .transfer c => return c.exec next t

def run (code : Code) : Nat → Nat → CPU → Option (Nat × CPU)
  | 0, p, t => some (p,t)
  | n+1, p, t => (tick code p t).bind fun s => run code n s.1 s.2

end FormLang.Machine.Proc
