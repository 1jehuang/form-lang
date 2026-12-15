import FormLang.Backend.X64Enc

/-! The Linux command-4 path of `bootstrap/linux.form`, at file offsets
0x180 and 0x2c9. The decimal stores are checked against the source, not
against the assembly comments. This does not prove execution of the Form
emitter or loading of the ELF. Code is assumed immutable at these offsets. -/
namespace FormLang.Stage2.LinuxPort
open Backend.X64

def source : String := include_str "../../bootstrap/linux.form"

def dispatchWords : List Nat :=
  [100912142244021064, 1622438266932494336, 9515830011643297793, 8215404110824866093]

def systemWords : List Nat :=
  [10036289367013637059, 8325827537394157571, 6019988994275362832,
   5443528310422981664, 14067067692989615920]

private def skip : Nat → List Char → List Char
  | 0, rest => rest
  | n + 1, rest => skip n ((rest.dropWhile (· != '\n')).drop 1)

private def rows : Nat → List Char → List (List Char)
  | 0, _ => []
  | n + 1, rest => (rest.takeWhile (fun c => c != '\n' && c != '#')) :: rows n (skip 1 rest)

/-- Lines numbered from one, including blank and comment-only lines. -/
def lines (s : String) (first count : Nat) : List (List Char) :=
  rows count (skip (first - 1) s.toList)

def stores (start : Nat) (ws : List Nat) : List (List Char) :=
  (ws.zipIdx start).map fun (w, i) =>
    "[base + ".toList ++ Nat.toDigits 10 i ++ "] = ".toList ++ Nat.toDigits 10 w ++ [' ', ' ']

-- A finite syntax check, including indices, decimal literals and order.
set_option maxRecDepth 20000 in
theorem source_stores : lines source 58 4 = stores 48 dispatchWords ∧
    lines source 101 5 = stores 89 systemWords := by
  unfold lines source
  rw [String.toList_ofList]
  decide +kernel

/-- File words are little endian. The last four bytes at 0x19c belong to
the next command test and the first byte at 0x2c8 is the reset port's RET. -/
def bytes (ws : List Nat) : List Nat := (ws.flatMap (le · 8)).map UInt8.toNat

inductive Op where
  | cmp (bits reg imm : Nat)
  | jae (rel : Int)
  | je (rel : Int)
  | mov (reg imm : Nat)
  | load (dst base disp : Nat)
  | store (base disp src : Nat)
  | syscall
  | ret
  deriving DecidableEq, Repr

/-- Extend `X64.dec` (Intel SDM Vol. 2, opcode tables) for unsigned
nonnegative imm8 in `83 /7 ib`, `JAE rel32`, `MOV r32,imm32`, `SYSCALL`
and the MOV pair with nonnegative disp8. For the latter, decode the same
ModRM with zero displacement, retaining the real displacement separately.
This is a partial decoder of bytes, not a validator for arbitrary naturals. -/
def decode (bs : List Nat) : Option (Op × Nat) :=
  match dec bs with
  | some (.jz rel, n) => some (.je rel, n)
  | some (.ld d b, n) => some (.load d b 0, n)
  | some (.st b s, n) => some (.store b 0 s, n)
  | some (.ret, n) => some (.ret, n)
  | _ => match bs with
    | 0x0f :: 0x05 :: _ => some (.syscall, 2)
    | 0x0f :: 0x83 :: tail => (rel4 tail).map fun rel => (.jae rel, 6)
    | 0x83 :: m :: imm :: _ =>
      if 0xf8 ≤ m ∧ imm < 128 then some (.cmp 32 (m % 8) imm, 3) else none
    | 0x48 :: 0x83 :: m :: imm :: _ =>
      if 0xf8 ≤ m ∧ imm < 128 then some (.cmp 64 (m % 8) imm, 4) else none
    | op :: tail =>
      if 0xb8 ≤ op ∧ op < 0xc0 then
        match tail with
        | a :: b :: c :: d :: _ => some (.mov (op - 0xb8) (leN [a,b,c,d]), 5)
        | _ => none
      else match tail with
        | opcode :: m :: disp :: _ =>
          if 0x48 ≤ op ∧ op < 0x50 ∧ m / 64 = 1 ∧ m % 8 ≠ 4 ∧ disp < 128 then
            match dec [op, opcode, m, 0] with
            | some (.ld d b, 4) => some (.load d b disp, 4)
            | some (.st b s, 4) => some (.store b disp s, 4)
            | _ => none
          else none
        | _ => none
    | _ => none

abbrev Code := List (Nat × Op × Nat)

/-- A block must decode completely, consuming exactly its bytes. -/
def block : Nat → Nat → List Nat → Option Code
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, pc, b :: tail => do
    let (op, len) ← decode (b :: tail)
    guard (0 < len ∧ len ≤ tail.length + 1)
    let rest ← block n (pc + len) ((b :: tail).drop len)
    return (pc, op, len) :: rest

def image : Option Code := do
  let dispatch ← block 28 (48 * 8) ((bytes dispatchWords).take 28)
  let system ← block 39 (89 * 8 + 1) ((bytes systemWords).drop 1)
  return dispatch ++ system

def code : Code :=
  [(0x180, .cmp 64 2 7, 4), (0x184, .jae 0x166, 6),
   (0x18a, .cmp 32 2 1, 3), (0x18d, .je 0x116, 6),
   (0x193, .cmp 32 2 4, 3), (0x196, .je 0x12d, 6),
   (0x2c9, .mov 3 0x100137e0, 5), (0x2ce, .load 0 3 0, 3),
   (0x2d1, .load 7 3 8, 4), (0x2d5, .load 6 3 16, 4),
   (0x2d9, .load 2 3 24, 4), (0x2dd, .load 10 3 32, 4),
   (0x2e1, .load 8 3 40, 4), (0x2e5, .load 9 3 48, 4),
   (0x2e9, .syscall, 2), (0x2eb, .store 3 56 0, 4), (0x2ef, .ret, 1)]

theorem image_decodes : image = some code := by decide +kernel

end FormLang.Stage2.LinuxPort
