import FormLang.Backend.X64Enc

/-! Differential check of the SDM decoder `X64.dec` against `objdump`.

Writes `blob.bin` (the encodings of many instruction forms, concatenated) and
`expect.txt` (one line per instruction: how `dec` reads those bytes, rendered in
objdump's Intel syntax). `scripts/x64-dec.sh` disassembles the blob and compares. -/

open FormLang.Backend.X64

def r64 : Array String := #["rax","rcx","rdx","rbx","rsp","rbp","rsi","rdi",
  "r8","r9","r10","r11","r12","r13","r14","r15"]
def r32 : Array String := #["eax","ecx","edx","ebx","esp","ebp","esi","edi",
  "r8d","r9d","r10d","r11d","r12d","r13d","r14d","r15d"]
def r16 : Array String := #["ax","cx","dx","bx","sp","bp","si","di",
  "r8w","r9w","r10w","r11w","r12w","r13w","r14w","r15w"]
def r8 : Array String := #["al","cl","dl","bl","spl","bpl","sil","dil",
  "r8b","r9b","r10b","r11b","r12b","r13b","r14b","r15b"]

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- `[base]` as objdump prints it (`rbp`/`r13` carry the disp8 0). -/
def mem (b : Nat) : String :=
  if b % 8 = 5 then s!"[{r64[b]!}+0x0]" else s!"[{r64[b]!}]"

def sib (b i s : Nat) : String :=
  let sc := 2 ^ s
  if b % 8 = 5 then s!"[{r64[b]!}+{r64[i]!}*{sc}+0x0]" else s!"[{r64[b]!}+{r64[i]!}*{sc}]"

/-- Render a decoded instruction at byte `pc` with length `n`. -/
def render (pc n : Nat) : XInstr → String
  | .movI rd v => s!"movabs {r64[rd]!},{hex v}"
  | .lea rd b i => s!"lea {r64[rd]!},{sib b i 0}"
  | .leaS rd b i => s!"lea {r64[rd]!},{sib b i 3}"
  | .ld rd b => s!"mov {r64[rd]!},QWORD PTR {mem b}"
  | .st b rs => s!"mov QWORD PTR {mem b},{r64[rs]!}"
  | .movR rd rs => s!"mov {r64[rd]!},{r64[rs]!}"
  | .zero r => s!"xor {r32[r]!},{r32[r]!}"
  | .subR rd rs => s!"sub {r64[rd]!},{r64[rs]!}"
  | .cmovb rd rs => s!"cmovb {r64[rd]!},{r64[rs]!}"
  | .test r => s!"test {r64[r]!},{r64[r]!}"
  | .jz o => s!"je {hex ((pc + n + o) % 2 ^ 64).toNat}"
  | .jmp o => s!"jmp {hex ((pc + n + o) % 2 ^ 64).toNat}"
  | .push r => s!"push {r64[r]!}"
  | .pop r => s!"pop {r64[r]!}"
  | .ret => "ret"
  | .mfence => "mfence"
  | .ldz 1 rd b => s!"movzx {r64[rd]!},BYTE PTR {mem b}"
  | .ldz 2 rd b => s!"movzx {r64[rd]!},WORD PTR {mem b}"
  | .ldz _ rd b => s!"mov {r32[rd]!},DWORD PTR {mem b}"
  | .stn 1 b rs => s!"mov BYTE PTR {mem b},{r8[rs]!}"
  | .stn 2 b rs => s!"mov WORD PTR {mem b},{r16[rs]!}"
  | .stn _ b rs => s!"mov DWORD PTR {mem b},{r32[rs]!}"

def regs : List Nat := List.range 16

open FormLang.Isa in
def fenced := lowerA (compile (.seq (.seq (.basic (.st 0 1)) (.basic .fence)) (.basic (.ld 16 2))))

-- Check placement as well as the mnemonic and byte length checked by objdump.
example : fenced = .ok [.leaS T GP 7, .st T 6, .mfence, .leaS T GP 2, .ld 0 T, .ret] := rfl

def forms : List (XInstr × Int) :=
  (regs.flatMap fun a => regs.flatMap fun b =>
    [.ld a b, .st a b, .movR a b, .subR a b, .cmovb a b, .ldz 1 a b, .ldz 2 a b, .ldz 4 a b,
      .stn 1 a b, .stn 2 a b, .stn 4 a b] ++
    (if b = 4 then [] else [.lea a 15 b, .leaS a b b, .lea a b b])).map (·, 0) ++
  (regs.flatMap fun a => [.zero a, .test a, .push a, .pop a, .movI a (2 ^ 64 - 1 - a),
    .movI a (a * 0x0123456789abcdef % 2 ^ 64)]).map (·, 0) ++
  (fenced.toOption.getD []).map (·, 0) ++
  [(.ret, 0), (.jz 0, 0), (.jz 0, -6), (.jz 0, 1000), (.jz 0, -(2 ^ 31)), (.jz 0, 2 ^ 31 - 1),
    (.jmp 0, 0), (.jmp 0, -5), (.jmp 0, 77777), (.jmp 0, -(2 ^ 31)), (.jmp 0, 2 ^ 31 - 1)]

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "."
  let mut blob : Array UInt8 := #[]
  let mut lines : Array String := #[]
  let mut bad := 0
  for (i, rel) in forms do
    match enc rel i with
    | .error e => IO.eprintln s!"encode error {e}"; bad := bad + 1
    | .ok bs =>
      let pc := blob.size
      match dec (bs.map UInt8.toNat) with
      | some (d, n) =>
        if n != bs.length then bad := bad + 1
        lines := lines.push (render pc n d)
      | none => IO.eprintln s!"dec rejected {repr i}"; bad := bad + 1
      blob := blob ++ bs.toArray
  IO.FS.writeBinFile (dir / "blob.bin") ⟨blob⟩
  IO.FS.writeFile (dir / "expect.txt") ("\n".intercalate lines.toList ++ "\n")
  IO.println s!"{lines.size} instructions, {blob.size} bytes"
  return if bad == 0 then 0 else 1
