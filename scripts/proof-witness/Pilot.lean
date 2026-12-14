import FormLang.Architecture.ServicePilotPorts
import FormLang.Architecture.ServicePilotCode
open FormLang.Architecture
open FormLang.Architecture.ServicePilotRestore

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected pilot ELF path")
  let b ← IO.FS.readBinFile path
  unless taskCheck b do throw (IO.userError "unexpected task register setup")
  for (start,stop) in [(0x1012,0x1019),(0x1058,0x107d),(0x2098,0x20ae)] do
    for i in [start:stop] do
      if taskCheck (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated task setup at {i}")
  IO.println "PASS: LGDT, task setup and descriptor, 66 mutation controls"
  unless ServicePilotPorts.check b do throw (IO.userError "unexpected device initialization")
  for i in [0x10c9:0x1116] do
    if ServicePilotPorts.check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated device initialization at {i}")
  IO.println "PASS: UART, PIT and PIC initialization, 77 mutation controls"
  unless ServicePilotCode.check b do throw (IO.userError "unexpected generated procedure bytes")
  for i in [0x19000,0x19005,0x1670,0x16c0,0x19030] do
    if ServicePilotCode.check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated procedure at {i}")
  IO.println "PASS: dispatcher, reset, guest and user entry, 5 mutation controls"
  unless accept b do throw (IO.userError "unexpected pilot restore or paging bytes")
  for i in [0x1337:0x1383] do
    if check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated resume/restore byte at {i}")
  IO.println "PASS: pilot resume setup + restore bytes, 76 mutation controls"
  for t in [FormLang.Sys.KBootPages.Tenant.a, .b] do
    let root := FormLang.Sys.KBootPages.root t
    let table := 8192 + (root - 257) * 4096
    for off in [0,4096,8192 + 8,12288,12288 + 4*8,6*4096 + 8] do
      let i := table + off
      if accept (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated paging word at {i}")
  IO.println "PASS: both pilot CR3 words, 4096 table entries, 12 mutation controls"
