import FormLang.Sys.KGuest
import FormLang.Backend.X64
import FormLang.Backend.Rv64

/-!
Local integration (from the form-lang root):

    export PATH="$HOME/.elan/bin:$PATH"
    lake build FormLang.Sys.KGuest FormLang.Backend.X64 FormLang.Backend.Rv64
    scripts/check-proof.py FormLang/Sys/KGuest.lean
    lake env lean --run scripts/kguest/Test.lean

Import `FormLang.Sys.KGuest` and evaluate `KGuest.guest` with r0..3 set. Read
r4 then r5 before reuse. These are ISA register outputs, NOT a SysV return
value. The encoding smoke tests do not execute native code or install an ABI
wrapper. Set the backend memory base and supply a valid span as described in
KGuest.lean. Interpreter fuel here is independent of the guest's r3 budget.
-/
open FormLang FormLang.Sys FormLang.Sys.KGuest FormLang.Isa

private def allowed (r : Nat) : Bool := r ≤ 5 || (16 ≤ r && r ≤ 19)

-- Fail closed on any new instruction, store, register or load source.
private def permitted : Instr → Bool
  | .basic (.li d _) => allowed d
  | .basic (.add d a b) | .basic (.sub d a b) => allowed d && allowed a && allowed b
  | .basic (.ld 18 1) => true
  | .bz r _ => allowed r
  | .jmp _ => true
  | _ => false

example : (compile guest).all permitted = true := by decide

private def check (a : Nat) (words : List Nat) (gas ok result reads : Nat)
    (len : Nat := words.length) : IO Unit := do
  let s : MSt := ⟨fun | 0 => a | 1 => 37 | 2 => len | 3 => gas | _ => 0xdead,
    fun i => if i < 37 then 99 else words[i-37]?.getD 77⟩
  let some (t, c) := Isa.exec 128 guest s | throw <| IO.userError "interpreter ran out of fuel"
  unless t.regs 4 == ok && t.regs 5 == result && t.regs 0 == a &&
      t.regs 1 == 37 + reads && t.regs 3 == gas - reads &&
      c.get .load == reads && c.get .store == 0 && c.get .flush == 0 &&
      c.get .instr ≤ 19 * reads + 12 && c.get .branch ≤ 11 * reads + 4 &&
      interpret s.mem a 37 len gas == (if ok == 1 then some result else none) do
    throw <| IO.userError <|
      s!"a={a} words={words} len={len} gas={gas}: got ({t.regs 4},{t.regs 5}), " ++
      s!"instr={c.get .instr} load={c.get .load} store={c.get .store} " ++
      s!"branch={c.get .branch} flush={c.get .flush}"

def main : IO Unit := do
  let code := compile guest
  let .ok x := Backend.X64.lowerA code >>= Backend.X64.encodeAll
    | throw <| IO.userError "x64 lowering/encoding failed"
  let .ok rv := Backend.Rv64.lower code | throw <| IO.userError "RV64 lowering failed"
  IO.println s!"encoding only: x64 {x.size} bytes, RV64 {rv.length} words"
  for a in [:256] do
    check a [] 0 1 a 0
    check a [0] 1 1 a 1
    check a [1] 1 1 (if a == 255 then 0 else a+1) 1
    check a [2] 1 1 (if a == 0 then 255 else a-1) 1
    check a [1,0,2] 3 1 a 3
    check a [1,0,2] 2 0 0 2
  for bad in [3, 4, 255, 256, 257, 258, 2^64-1] do
    check 42 [bad,1] 2 0 0 1
    check 42 [1,bad,2] 3 0 0 2
    check 42 [1,bad] 100 1 43 1 1
  check 99 [2] 0 0 0 0 (2^60)
  check 99 [2,2] 1 0 0 1 (2^60)
  check 255 (List.replicate 64 2) 64 1 191 64
  IO.println "KGuest: all ISA regressions passed"
