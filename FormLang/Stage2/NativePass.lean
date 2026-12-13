import FormLang.Stage2.NativeCompiler
import FormLang.Stage2.SysCompiler

/-! First pass for the self-hosting compiler. Input comes from Stage1, so its
end is on a whole record. The table includes the address of the final ecall.
Branch words are reserved here, never published before pass two succeeds. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SysCodegen NativeCompiler

local infixr:30 " >>> " => thenBlock
private def imm (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def store (a v : Nat) := Sys.store (Sys.arg a) (Sys.arg v)
private def ifz (r : Nat) := Sys.ifZero (Sys.arg r)

def table := 0x400000
def elf := 0x500000
def payload := elf + 0x1400
def maxRecords := 0xEC000 / 4 - 1

/-- One record can expand to at most eight slots. Even a rejected oversized
payload stays in the mapped region. The final length check precedes publication. -/
theorem layout : OUT + 4 * maxRecords ≤ table ∧ table + maxRecords < elf - 1 ∧
    payload + 8 * maxRecords + 1 ≤ 2^24 := by decide

/-- A far loop exit uses a short conditional and two unconditional jumps.
`bz +2` enters the exit jump, the other jump skips it. The back edge returns
exactly to the conditional. Keep the body structured in the printed source. -/
def loop (r : Nat) (body : Sys.Sys Unit) : Sys.Sys Unit := do
  let (_, s) ← Sys.block body
  let n : Int := (compile s).length
  Sys.emit (.seq (.asm [.bz r 2, .jmp 2, .jmp (n+2)])
    (.seq s (.asm [.jmp (-(n+3))])))

def dispatchRecord (literal : Sys.Sys Unit) : Sys.Sys Unit :=
  ifz 3 (bounded 4 26 (canonical 6 literal))
    (imm 9 6 >>> sub 8 9 3 >>> ifz 8
      (bounded 3 7 (imm 9 1 >>> add 2 2 9)) NativeCompiler.dispatch)

def pass (literal : Sys.Sys Unit) : Sys.Sys Unit :=
  imm 1 OUT >>> imm 2 payload >>> imm 26 table >>> imm 12 0 >>>
  imm 9 (OUT-1) >>> setLoad (Sys.arg 10) (Sys.arg 9) >>> sub 10 10 1 >>>
  imm 9 (4 * maxRecords) >>> sub 8 10 9 >>> ifz 8
    (loop 10 (store 26 2 >>> imm 9 1 >>> add 26 26 9 >>> readRecord >>>
       dispatchRecord literal >>> imm 9 4 >>> sub 10 10 9) >>>
     ifz 12 (store 26 2 >>> emitChunks [(0x73, [])] >>>
       imm 11 table >>> sub 10 26 11) (Sys.emit .skip)) reject

def translate (literal relocate package : Sys.Sys Unit) :=
  (imm 1 (IN-1) >>> store 1 21 >>> pass literal >>>
      ifz 12 (relocate >>> ifz 12 package (Sys.emit .skip)) (Sys.emit .skip))

/-- Invalidate any stale ELF cursor and only enter native translation on success. -/
def guard (body : Sys.Sys Unit) :=
  imm 1 (elf-1) >>> imm 2 0 >>> store 1 2 >>>
  imm 1 (OUT-1) >>> setLoad (Sys.arg 3) (Sys.arg 1) >>>
  imm 8 1 >>> sub 8 8 3 >>> ifz 8
    body (Sys.emit .skip)

/-- On any rejection the native cursor stays zero, independently of stale RAM.
The serialized end saved by the frontend is available for the stage1 replay. -/
def compiler (validate literal relocate package : Sys.Sys Unit) : Sys.Sys Unit :=
  validate >>> Sys.ifZero (Sys.arg 23) SysCompiler.compiler SysCompiler.failure >>>
  guard (translate literal relocate package)

end FormLang.Stage2.NativePass
