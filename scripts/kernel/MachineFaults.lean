import FormLang.Machine.Admission

namespace FormLang.Machine.KernelFaults
open Proc

private def flip (f : File) (off : Nat) (mask : UInt8 := 1) : IO File := do
  if h : off < f.size then return f.set off (f[off] ^^^ mask)
  throw <| IO.userError s!"missing byte at {off}"

private def reject (label reason : String) (i : Inputs) (f : File) : IO Unit := do
  match Kernel.admit i f with
  | .ok _ => throw <| IO.userError s!"accepted {label}"
  | .error e =>
    unless e == reason do throw <| IO.userError s!"unexpected rejection for {label}: {e}"
    IO.println s!"admit rejected {label}: {e}"

private def translated (f : File) (k : Kernel.Image) (label : String)
    (select : Stmt → Bool) (skip : Stmt → Nat) (lastByte : Bool) : IO Unit := do
  let some s := k.sites.find? (select ·.stmt)
    | throw <| IO.userError s!"no site for {label}"
  let mut pc := s.pc
  for _ in [:skip s.stmt] do
    let some (_,next) := (text f).fetch pc | throw <| IO.userError s!"decode {label}"
    pc := next
  let some (_,stop) := (text f).fetch pc | throw <| IO.userError s!"decode {label}"
  unless stop ≤ s.fall do throw <| IO.userError s!"outside site: {label}"
  let off := BootTables.index (if lastByte then stop - 1 else pc + 1)
  let bad ← flip f off
  if Kernel.code bad k then throw <| IO.userError s!"accepted {label}"
  IO.println s!"code rejected {label} in {s.owner} at file offset {off}"

def test (dir path : System.FilePath) : IO Unit := do
  let i ← readInputs dir
  let f := (← IO.FS.readBinFile path).data
  let k ← IO.ofExcept (Kernel.admit i f)
  IO.println s!"clean admission: {k.sites.length} sites"
  let reason := "invalid boot, trap or primitive bytes"
  reject "ELF magic" reason i (← flip f 0)
  reject "handler call displacement" reason i (← flip f 0x14b9)
  -- PT_LOAD #1: add write permission to RX.
  let rwx ← flip f (BootElf.word f 28 + 32 + 24) 2
  if Kernel.fixed rwx k then throw <| IO.userError "accepted RWX"
  IO.println "fixed rejected RWX"
  for (label,off) in [("boot entry",0x100c), ("TSS access",0x23000+45),
      ("syscall user CS",0x1449), ("timer EOI port",0x1475),
      ("IRETQ",0x15a1), ("raw copy",0x15a6)] do
    let bad ← flip f off
    if Kernel.fixed bad k then throw <| IO.userError s!"accepted {label}"
    IO.println s!"fixed rejected {label} at file offset {off}"
  -- A nonzero arity guarantees a frame and at least one parameter save.
  let param : Stmt → Bool := fun | .enter n _ => n > 0 | _ => false
  translated f k "stack allocation" param (fun _ => 2) true
  translated f k "parameter spill" param (fun _ => 3) true
  translated f k "arithmetic opcode" (fun | .binary _ .add _ _ => true | _ => false) (fun _ => 2) false
  translated f k "branch displacement" (fun | .branch .. => true | _ => false) (fun _ => 3) true
  translated f k "call displacement" (fun | .call .. => true | _ => false)
    (fun | .call _ vs => vs.length | _ => 0) true
  let some (name,arity) := i.ordinary.head? | throw <| IO.userError "empty inventory"
  reject "profile arity" "source/profile disagreement"
    { i with ordinary := (name,arity+1) :: i.ordinary.drop 1 } f
  let some src := i.sources.find? (fun (n,src) =>
      match readModule src (n == "Entry") with
      | .ok m => !m.functions.isEmpty
      | .error _ => false) | throw <| IO.userError "empty sources"
  reject s!"missing source {src.1}" "source/profile disagreement"
    { i with sources := i.sources.filter (·.1 != src.1) } f

end FormLang.Machine.KernelFaults

def main (args : List String) : IO Unit := do
  let [dir,path] := args | throw <| IO.userError "expected kernel directory and ELF"
  FormLang.Machine.KernelFaults.test dir path
