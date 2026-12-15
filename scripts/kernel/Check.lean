import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentIdle
import FormLang.Architecture.ServiceResidentWipeCode
import FormLang.Architecture.ServiceResidentAdmissionCode
import FormLang.Architecture.ServiceResidentPrologue
import FormLang.Architecture.ServiceResidentResetCode
open FormLang.Architecture
open FormLang.Architecture.ServiceResidentWitnessElf

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"resident ELF: {name} failed")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: Check.lean resident.elf")
  let b ← IO.FS.readBinFile path
  require "whole file identity" (b == ServiceResidentWitnessElf.resident)
  require "ELF layout" (ServiceResidentImage.layout b)
  require "page tables and user mappings" (ServiceResidentPages.check b)
  require "startup" (ServiceResidentImage.startup b)
  require "native guest and retirement" (ServiceResidentImage.guest b)
  require "controller calls and generated scheduler" (ServiceResidentImage.linked b)
  require "aggregate" (ServiceResidentImage.check b)
  -- Exercise each sub-check independently of the full-file identity guard.
  for off in [0x1010,0x10c9,0x1383] do
    require "startup mutation" (!ServiceResidentImage.startup (b.set! off (b[off]! ^^^ 1)))
  for off in [0x18,0x40,0x4000,0x7008,0xa008,0xe000,0x10000,0x14008] do
    require "layout mutation" (!ServiceResidentPages.check (b.set! off (b[off]! ^^^ 1)))
  for off in [0x1239,0x1310,0x1337,0x140f,0x151d,0x15a4,0x1670,0x16c0,0x19030] do
    require "guest mutation" (!ServiceResidentImage.guest (b.set! off (b[off]! ^^^ 1)))
  for (pc,_) in ServiceResidentImage.calls do
    let off := ServiceResidentImage.offset pc
    for i in [off:off+5] do
      require "call mutation" (!ServiceResidentImage.linked (b.set! i (b[i]! ^^^ 1)))
  for i in [0x18c40:0x18cef] do
    require "scheduler mutation" (!ServiceResidentImage.linked (b.set! i (b[i]! ^^^ 1)))
  for (name, test, ranges) in [
      ("stack setup", Prologue.code, [(0x182bb,0x182c0),(0x183f4,0x1841b)]),
      ("scheduler caller", Scheduler.windows, [(0x18180,0x181ae),(0x181c0,0x181dd),
        (0x184a6,0x184c0),(0x184c5,0x184d4),(0x1851e,0x185ad),(0x18af0,0x18b26)]),
      ("admission", Admission.templates, [(0x184c0,0x184ce),(0x1851e,0x1853e),
        (0x185bb,0x186f2),(0x18805,0x1880a),(0x189b8,0x189bf),(0x18b51,0x18b64)]),
      ("staging readback", ServiceResidentReset.check, [(0x18713,0x18784)]),
      ("controller return", Return.code, [(0x13d5,0x13da),(0x18b90,0x18bac),
        (0x18bf4,0x18c19),(0x18450,0x1847b),(0x1848b,0x1848f)]),
      ("idle IRQ and restore", ServiceResidentIdle.check, [(0x15f9,0x1624),(0x163d,0x1643),
        (0x18124,0x18129),(0x1847f,0x18484)]),
      ("terminal erasure", ServiceResidentWipe.check, [(0x13da,0x13e8),(0x1629,0x163d),(0x18000,0x180b3)])] do
    require name (test b)
    for (a,z) in ranges do
      for i in [a:z] do
        require s!"{name} mutation at offset {i}" (!test (b.set! i (b[i]! ^^^ 1)))
  IO.println s!"PASS: all {b.size} resident bytes match Lean, checked roots, guest, scheduler, idle and terminal controls"
