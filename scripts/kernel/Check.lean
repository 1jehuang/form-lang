import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentIdle
import FormLang.Architecture.ServiceResidentWipeCode
open FormLang.Architecture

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
  require "idle IRQ and restore" (ServiceResidentIdle.check b)
  require "terminal erasure" (ServiceResidentWipe.check b)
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
  for (test, ranges) in [
      (ServiceResidentIdle.check, [(0x15f9,0x1624),(0x163d,0x1643),
        (0x18124,0x18129),(0x1847f,0x18484)]),
      (ServiceResidentWipe.check, [(0x13da,0x13e8),(0x1629,0x163d),(0x18000,0x180b3)])] do
    for (a,z) in ranges do
      for i in [a:z] do
        require "idle/wipe mutation" (!test (b.set! i (b[i]! ^^^ 1)))
  IO.println s!"PASS: all {b.size} resident bytes match Lean, checked roots, guest, scheduler, idle and terminal controls"
