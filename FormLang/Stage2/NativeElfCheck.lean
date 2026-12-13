import Std.Data.HashMap
import FormLang.Stage2.NativeElf

/-! Executable differential gate for the Sys ELF writer, using dirty memory.
Run `lake env lean --run FormLang/Stage2/NativeElfCheck.lean`. -/
open FormLang Isa Stage2.NativeElf Backend.Rv64

private def program := compile (Sys.gen package)

/-- Execute the actual Form instructions. Snapshot registers periodically
and record individual stores to avoid quadratic lookup in chains of `upd`. -/
private def runPackage (stop : Nat) (data : Nat → Nat) : IO MSt := do
  let code := program.toArray
  let mut pc : Int := 0
  let mut st : MSt := ⟨fun r => if r = 2 then stop else 17, data⟩
  let mut writes : Std.HashMap Nat Nat := {}
  for i in [0:100000] do
    if pc == code.size then break
    let some instr := code[pc.toNat]? | throw (IO.userError "invalid pc")
    let (next, out, _) := stepI instr pc st
    if let .basic (.stw ..) := instr then throw (IO.userError "unexpected sub-word store")
    if let .basic (.st addr _) := instr then
      let p := st.regs addr
      unless base - 1 ≤ p && p < payload do throw (IO.userError s!"out-of-shell write at {p}")
      writes := writes.insert p (out.mem p)
    st := out
    if i % 32 == 31 then
      let regs := (Array.range 27).map st.regs
      st := {st with regs := fun r => regs[r]!}
    pc := next
    if pc < 0 then throw (IO.userError "negative pc")
  unless pc == code.size do throw (IO.userError "ELF packager exhausted fuel")
  st := {st with mem := fun a => writes.getD a (data a)}
  unless st.regs 2 == stop && st.mem (base - 2) == data (base - 2) && st.mem stop == data stop do
    throw (IO.userError "ELF packager clobbered cursor or adjacent memory")
  return st

private def compareImage (code : List Instr) : IO Unit := do
  let .ok words := Reloc.words code | throw (IO.userError "reference lowering failed")
  let .ok img := image code | throw (IO.userError "reference packaging failed")
  let stop := payload + words.length
  let data := words.toArray
  let st ← runPackage stop fun a => if payload ≤ a && a < stop then data[a - payload]! else 0xdeadbeef
  unless st.mem (base - 1) == stop do throw (IO.userError "wrong published end")
  let actual := (List.range (stop - base)).map fun i => st.mem (base + i)
  unless actual.all (· < 2^32) && (words32 actual).toArray == (elf img).data do
    throw (IO.userError s!"ELF mismatch for {code.length} input instructions")

def main : IO Unit := do
  let code := program
  let .ok _ := image code | throw (IO.userError "packager itself is not lowerable")
  compareImage []
  compareImage code
  let limit := payload + maxWords
  let st ← runPackage limit (fun _ => 99)
  unless st.mem (base - 1) == limit && st.mem (base + 24) == 0xf0000 && st.mem (base + 26) == 0xf0000 do
    throw (IO.userError "last legal payload did not publish correctly")
  for stop in [0, payload, limit + 1, 2^64 - 1] do
    let rejected ← runPackage stop (fun _ => 99)
    unless rejected.mem (base - 1) == 0 && rejected.mem base == 99 do
      throw (IO.userError s!"invalid end {stop} was not rejected cleanly")
  IO.println s!"PASS Sys ELF: exact bytes, bounds and publication ({code.length} Form instructions)"
