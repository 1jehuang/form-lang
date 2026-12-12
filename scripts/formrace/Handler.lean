import FormLang.Sys.KImage
import FormLang.Backend.Rv64
open FormLang Isa Sys Syscall KCapstone KCapstone2 Stage2 SelfHost

private def handler := kcall2 1024 128 16
private def text := toText handler ++ "\n"
private def image := assemble (compile handler)

/-- Run the bytes, not the source interpreter. -/
private def run (fetch : Int → Option Instr) : Nat → Int → MSt → Option (MSt × Cost Res)
  | 0, _, _ => none
  | n+1, pc, s => do
    if pc = (compile handler).length then return (s, 0)
    let i ← fetch pc
    let (next, t, c) := stepI i pc s
    let (u, d) ← run fetch n next t
    return (u, c+d)

private def probe (b : ByteArray) : IO Unit := do
  unless b == (⟨(image.flatMap (Backend.Rv64.le · 8)).toArray⟩ : ByteArray) do
    throw (IO.userError "handler byte mismatch")
  let word := fun j => (List.range 8).foldl (fun n k => n + b[8*j+k]!.toNat * 256^k) 0
  let fetch := fetchW word 0 (compile handler).length
  let mut count := 0
  for tenant in [0,1] do
    let own := 2048 + tenant*16
    let other := 2048 + (1-tenant)*16
    let table := 512 + 16*tenant
    let row := Kernel.rec tenant
    for permitted in [true,false] do
      let target := if permitted then own else other
      let m := [(Kernel.CUR,row),(row,own),(row+1,own+16),(row+128,table),
        (table,target),(table+15,target),(target,77)].foldl
        (fun f p => upd f p.1 p.2) (fun _ => 0)
      for addr in [0,15,10000] do
        for op in [Tenancy.Spec.Op.ld addr,.st addr 42,.call addr] do
          let some (s,c) := run fetch 100 0 (arm op ⟨fun _ => 0,m⟩)
            | throw (IO.userError "handler did not return")
          let write := opCode op == 1
          unless c == kcost2 op permitted && s.regs RES == (if permitted && !write then 77 else 0) &&
              s.mem target == (if permitted && write then 42 else 77) do
            throw (IO.userError s!"handler mismatch: tenant={tenant}, op={opCode op}, allowed={permitted}")
          count := count + 1
  IO.println s!"Form handler: {b.size} bytes, {count} translated calls with exact costs"

def main (args : List String) : IO Unit := do
  match args with
  | ["source", path] =>
    unless (Front.parseString text).map ser == some (ser handler) do
      throw (IO.userError "handler frontend mismatch")
    IO.FS.writeFile path text
  | ["check", path] => probe (← IO.FS.readBinFile path)
  | _ => throw (IO.userError "expected source|check and path")
