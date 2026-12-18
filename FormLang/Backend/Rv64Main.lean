import FormLang.Backend.Rv64
import FormLang.Sys.Encode
import FormLang.Sys.KRace

/-!
# `rv64boot`: build bootable RV64 ELF images of checked Form programs

`lake exe rv64boot OUTDIR` writes

* `empty.elf`  : the empty Isa program (calibrates monitor overhead),
* `kernel.elf` : the multi-tenant kernel demo (banner, ring of 3 tenants,
  6 scheduler `yield`s in a `whilenz` loop printing the running tenant, one
  `tAlloc` per round),
* `store-zero.elf`: one store through the virtual zero-address temporary,
* `form-kernel.elf`: independent supervisor workload with IPC and dynamic mapping.
* `<name>.expect` : predicted UART text and predicted counts for each image.

The statements here are independent references, not the input to `./form`.
`scripts/rv64/` supplies the maintained sources. Match the full Form ISA and
boot ELF (including monitor and tables) before publishing any fixture.
-/

open FormLang FormLang.Isa FormLang.Sys FormLang.Backend.Rv64

namespace FormLang.Backend.Rv64Demo

def seqs : List Stmt → Stmt
  | [] => .asm []
  | [s] => s
  | s :: t => .seq s (seqs t)

def putsS (s : String) : List Stmt := s.toList.map fun c => Mmio.putc c.toNat

/-- `mem[a] ← n` using registers 16, 17. -/
def poke (a n : Nat) : Stmt :=
  .seq (.seq (.basic (.li 16 a)) (.basic (.li 17 n))) (.basic (.st 16 17))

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
def printCur : Stmt := seqs [
  .basic (.li 16 Kernel.CUR), .basic (.ld 17 16), .basic (.li 18 NAMES),
  .basic (.add 19 17 18), .basic (.ld 20 19), .basic (.li 21 Mmio.UART.base),
  .basic (.st 21 20)]

/-- `r0 ← mem[CUR]` (the allocator's calling convention). -/
def loadCur : Stmt := .seq (.basic (.li 16 Kernel.CUR)) (.basic (.ld 0 16))

def CNT : Nat := 25
def ONE : Nat := 26

def kernel : Stmt := seqs <|
  putsS "Sys kernel on RV64: " ++ initRing ++
  [ .basic (.li CNT ROUNDS), .basic (.li ONE 1),
    .whilenz CNT (seqs [Kernel.yield, printCur, loadCur, Kernel.tAlloc 8,
      .basic (.sub CNT CNT ONE)]) ] ++
  putsS "\n"

def st0 : MSt := ⟨fun _ => 0, fun _ => 0⟩

/-- Explicit zero address in a virtual temporary, outside the mapped ABI
register file. Source writes word zero from r0 without clobbering a caller
register. The RV payload must be a single SD followed by the common ECALL. -/
def storeWordZero : Stmt := .seq (.basic (.li 27 0)) (.basic (.st 27 0))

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

private def bootElf (name : String) (C : List Instr) : IO ByteArray := do
  match image C with
  | .error e => throw (IO.userError s!"{name}: {e}")
  | .ok img => return elf img

/-- `./form --kind elf` does not implement the virtual r27 convention. For
this fixture only, decode the checked Form-produced little-endian ISA and
use the existing `lowerZeroB` path. Never substitute the reference bytes. -/
private def storeZeroElf (isa : ByteArray) : IO ByteArray := do
  let words := (List.range (isa.size / 8)).map fun i =>
    (isa.extract (8*i) (8*i+8)).toList.foldr (fun b n => b.toNat + 256*n) 0
  let some C := decodeAll words | throw (IO.userError "store-zero: invalid Form ISA")
  bootElf "store-zero" C

private def checkedImages (work : System.FilePath) : IO (List (String × List Instr × ByteArray)) := do
  let reference := work / "reference"
  IO.FS.createDirAll reference
  let progs := [("empty", ([] : List Instr)), ("kernel", compile kernel),
                ("store-zero", compile storeWordZero), ("form-kernel", compile KRace.kernel)]
  let refs ← progs.mapM fun (name, C) => do
    let isa : ByteArray := ⟨((assemble C).flatMap (le · 8)).toArray⟩
    let expected ← bootElf name C
    IO.FS.writeBinFile (reference / s!"{name}.bin") isa
    IO.FS.writeBinFile (reference / s!"{name}.elf") expected
    return (name, C, isa, expected)
  discard <| IO.Process.run {cmd := "python3", args := #["-B", "scripts/rv64/build.py", work.toString]}
  -- Recheck the producer's actual outputs against our in-memory references.
  refs.mapM fun (name, C, expectedIsa, expectedElf) => do
    let isa ← IO.FS.readBinFile (work / s!"{name}.bin")
    if isa != expectedIsa then throw (IO.userError s!"{name}: Form ISA mismatch")
    let actual ← if name == "store-zero" then storeZeroElf isa
                 else IO.FS.readBinFile (work / s!"{name}.elf")
    if actual != expectedElf then throw (IO.userError s!"{name}: boot ELF mismatch")
    return (name, C, actual)

end FormLang.Backend.Rv64Demo

open FormLang.Backend.Rv64Demo in
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  let images ← IO.FS.withTempDir checkedImages
  IO.FS.createDirAll dir
  for (name, C, actual) in images do
    IO.FS.writeBinFile s!"{dir}/{name}.elf" actual
    let r := interp C st0 1000000
    IO.FS.writeFile s!"{dir}/{name}.expect"
      s!"rv_dynamic_pred={r.rv}\nisa_instr={r.cost.get .instr}\nuart={(uartOut C 1000000).quote}\n"
    IO.println (report name C)
  return 0
