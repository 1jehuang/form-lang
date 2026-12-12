import FormLang.Backend.Rv64
import FormLang.Sys.KRace

/-!
# `rv64boot`: build bootable RV64 ELF images of `Sys` programs

`lake exe rv64boot OUTDIR` writes

* `empty.elf`  : the empty Isa program (calibrates monitor overhead),
* `kernel.elf` : the `Sys` multi-tenant kernel demo (banner, ring of 3 tenants,
  6 scheduler `yield`s in a `whilenz` loop printing the running tenant, one
  `tAlloc` per round),
* `form-kernel.elf`: independent supervisor workload with IPC and dynamic mapping.
* `kernel.expect` : predicted UART text and predicted counts.
-/

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.Rv64

namespace FormLang.Backend.Rv64Demo

def seqs : List Stmt → Stmt
  | [] => .asm []
  | [s] => s
  | s :: t => .seq s (seqs t)

def putsS (s : String) : List Stmt := s.toList.map fun c => gen (Mmio.putc c.toNat)

/-- `mem[a] ← n` using registers 16, 17. -/
def poke (a n : Nat) : Stmt := gen (do let x ← imm a; let v ← imm n; store x v)

/-- Name table: word `NAMES + rec i` holds the tenant's letter. -/
def NAMES : Nat := 200

def N : Nat := 3
def ROUNDS : Nat := 6

def initRing : List Stmt :=
  (List.range N).flatMap (fun i =>
    let r := Kernel.rec i
    [poke r (1000 * (i + 1)), poke (r + 1) (1000 * (i + 1) + 500), poke (r + 2) (1000 * (i + 1)),
     poke (r + 3) (Kernel.rec ((i + 1) % N)), poke (NAMES + r) ('A'.toNat + i)]) ++
  [poke Kernel.CUR (Kernel.rec 0)]

/-- Print the current tenant's letter. -/
def printCur : Stmt := gen (do
  let c0 ← imm Kernel.CUR; let c ← load c0; let o ← imm NAMES; let a ← add c o
  let ch ← load a; let u ← imm Mmio.UART.base; store u ch)

/-- `r0 ← mem[CUR]` (the allocator's calling convention). -/
def loadCur : Stmt := .seq (.basic (.li 16 Kernel.CUR)) (.basic (.ld 0 16))

def CNT : Nat := 25
def ONE : Nat := 26

def kernel : Stmt := seqs <|
  putsS "Sys kernel on RV64: " ++ initRing ++
  [ .basic (.li CNT ROUNDS), .basic (.li ONE 1),
    .whilenz CNT (seqs [gen Kernel.yield, printCur, loadCur, gen (Kernel.tAlloc 8),
      .basic (.sub CNT CNT ONE)]) ] ++
  putsS "\n"

def st0 : MSt := ⟨fun _ => 0, fun _ => 0⟩

/-- Explicit zero address in a virtual temporary, outside the mapped ABI
register file. Source writes word zero from r0 without clobbering a caller
register. The RV payload must be a single SD followed by the common ECALL. -/
def storeWordZero : Stmt := gen (do let p ← imm 0; store p (arg 0)) 27

/-- UART text predicted by the reference Isa semantics (stores into the UART word). -/
def uartOut (C : List Instr) (fuel : Nat) : String := Id.run do
  let mut pc : Int := 0
  let mut s := st0
  let mut out := ""
  for _ in [0:fuel] do
    match fetch C pc with
    | none => return out
    | some i =>
      if let .basic (.st ra rs) := i then
        if s.regs ra = Mmio.UART.base then out := out.push (Char.ofNat (s.regs rs))
      let (pc', s', _) := stepI i pc s
      pc := pc'; s := s'
  return out

def report (name : String) (C : List Instr) : String :=
  let r := interp C st0 1000000
  s!"{name}: isa_static={C.length} isa_instr={r.cost.get .instr} isa_load={r.cost.get .load} " ++
  s!"isa_store={r.cost.get .store} isa_branch={r.cost.get .branch} rv_static={(lower C).toOption.map (·.length)} " ++
  s!"rv_dynamic_pred={r.rv} halted={r.halted}"

end FormLang.Backend.Rv64Demo

open FormLang.Backend.Rv64Demo in
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  let progs := [("empty", ([] : List Instr)), ("kernel", compile kernel),
                ("store-zero", compile storeWordZero), ("form-kernel", compile KRace.kernel)]
  for (name, C) in progs do
    match image C with
    | .error e => IO.eprintln s!"{name}: {e}"; return 1
    | .ok img =>
      IO.FS.writeBinFile s!"{dir}/{name}.elf" (elf img)
      let r := interp C st0 1000000
      IO.FS.writeFile s!"{dir}/{name}.expect"
        s!"rv_dynamic_pred={r.rv}\nisa_instr={r.cost.get .instr}\nuart={(uartOut C 1000000).quote}\n"
      IO.println (report name C)
  return 0
