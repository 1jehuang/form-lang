import FormLang.Stage2.SysCodegen
import FormLang.Backend.Rv64

/-! Construct the bootable ELF around a dynamically generated RV64 payload.
Each output cell holds one little-endian 32-bit word, including in the shell.
Only target-specific boot and trap stubs are fixed, never the payload. -/
namespace FormLang.Stage2.NativeElf
open SysCodegen Backend

def base : Nat := 0x500000
private def segment := base + 0x1000 / 4
def payload := segment + 0x4000 / 4
def maxWords : Nat := 0xec000 / 4

local infixr:30 " >>> " => thenBlock
private def li (r n : Nat) := Sys.setImm (Sys.arg r) n
private def add (d a b : Nat) := Sys.setAdd (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def sub (d a b : Nat) := Sys.setSub (Sys.arg d) (Sys.arg a) (Sys.arg b)
private def store (p r : Nat) := Sys.store (Sys.arg p) (Sys.arg r)
private def put (p v : Nat) := li 3 p >>> li 4 v >>> store 3 4

/-- r9 stays one. Fill `n` cells at a constant stride, increasing the value by `delta`. -/
private def fill (p n stride v delta : Nat) :=
  li 3 p >>> li 4 v >>> li 5 n >>> li 6 stride >>> li 7 delta >>>
  Sys.whileNz (Sys.arg 5) (store 3 4 >>> add 3 3 6 >>> add 4 4 7 >>> sub 5 5 9)

/-- Keep source tree depth logarithmic even for long stubs. -/
private def literals (ws : Array Nat) (start : Nat) : Nat → Sys.Sys Unit
  | 0 => Sys.emit .skip
  | 1 => li 4 ws[start]! >>> store 3 4 >>> add 3 3 9
  | n + 2 =>
    let k := (n + 2) / 2
    literals ws start k >>> literals ws (start + k) (n + 2 - k)
termination_by n => n
decreasing_by all_goals omega

private def stub (addr : Nat) (ws : List Nat) :=
  li 3 addr >>> literals ws.toArray 0 ws.length

/-- ELF64 header and one PT_LOAD. Padding and high halves are already zero.
Compute both sizes in bytes from the actual end, including the boot segment. -/
private def header :=
  put base 0x464c457f >>> put (base + 1) 0x10102 >>>
  put (base + 4) 0xf30002 >>> put (base + 5) 1 >>> put (base + 6) Rv64.RAM >>>
  put (base + 8) 64 >>> put (base + 13) 0x380040 >>> put (base + 14) 0x400001 >>>
  put (base + 16) 1 >>> put (base + 17) 7 >>> put (base + 18) 0x1000 >>>
  put (base + 20) Rv64.RAM >>> put (base + 22) Rv64.RAM >>> put (base + 28) 0x1000 >>>
  li 3 segment >>> sub 4 2 3 >>> add 4 4 4 >>> add 4 4 4 >>>
  li 3 (base + 24) >>> store 3 4 >>> li 3 (base + 26) >>> store 3 4

/-- Construct the three Sv39 tables. Each PTE occupies two cells. -/
private def tables :=
  let root := segment + 0x1000 / 4
  let l1 := root + 1024
  let l0 := l1 + 1024
  put (root + 2) (Rv64.pteTable Rv64.L1) >>>
  put (root + 4) (Rv64.pteLeafRWX Rv64.RAM) >>>
  put l1 (Rv64.pteTable Rv64.L0) >>>
  fill (l1 + 2) (Rv64.MEGAS - 1) 2 (Rv64.pteLeafRW (Rv64.BIG_PA + 0x200000)) (512 * 1024) >>>
  fill l0 512 2 (Rv64.pteLeafRW Rv64.DATA_PA) 1024 >>>
  put (l0 + 2 * (Sys.Mmio.UART.base * 8 / 4096)) (Rv64.pteLeafRW Rv64.UART_PA)

private def construct :=
  fill base (payload - base) 1 0 0 >>> header >>>
  stub segment (Rv64.boot (Rv64.RAM + 0x800)) >>>
  stub (segment + 0x800 / 4) Rv64.handler >>> tables >>>
  li 3 (base - 1) >>> store 3 2

/-- r2 is the exclusive payload end (including the final ecall). Clobbers
r3..7 and r9. Publish only a nonempty, in-bounds image. Invalidate stale
output before construction. Put the large block on the zero arm so the
conditional branch only skips a short jump. -/
def package : Sys.Sys Unit :=
  put (base - 1) 0 >>> li 9 1 >>>
  li 3 (payload + 1) >>> sub 4 3 2 >>>
  li 3 (payload + maxWords) >>> sub 5 2 3 >>> add 4 4 5 >>>
  Sys.ifZero (Sys.arg 4) construct (Sys.emit .skip)

end FormLang.Stage2.NativeElf
