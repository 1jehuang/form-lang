import FormLang.Architecture.ServicePilotReset
import FormLang.Architecture.ServicePilotReturn
import FormLang.Architecture.ServicePilotTerminal
import FormLang.Architecture.ServicePilotWipe
import FormLang.Architecture.ServicePilotConsole
import FormLang.Architecture.ServicePilotStart
import FormLang.Architecture.ServicePilotEnter
import FormLang.Architecture.ServicePilotHandler
import FormLang.Architecture.ServicePilotIDT
import FormLang.Architecture.ServicePilotFaultVector
import FormLang.Architecture.ServicePilotMode
import FormLang.Architecture.ServicePilotPorts
import FormLang.Architecture.ServicePilotCode
import FormLang.Architecture.ServicePilotRetirement
open FormLang.Architecture
open FormLang.Architecture.ServicePilotRestore

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected pilot ELF path")
  let b ← IO.FS.readBinFile path
  unless b == ServicePilotWitnessElf.pilot do
    throw (IO.userError "pilot ELF differs from the kernel-checked witness; review the linked artifact before regenerating it")
  IO.println s!"PASS: all {b.size} bytes match the embedded pilot ELF"
  let boot := fun image => ServicePilotMode.entryCheck image && ServicePilotMode.check image
  unless boot b do throw (IO.userError "unexpected protected-mode entry")
  for (start,stop) in [(24,28),(0x1000,0x100c),(0x1010,0x1058),(0x2078,0x2098),(0x20a8,0x20ae)] do
    for i in [start:stop] do
      if boot (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated startup byte at {i}")
  IO.println "PASS: entry, mode switch and segments, 126 mutation controls"
  unless ServicePilotEnter.check b do throw (IO.userError "unexpected guest staging")
  for i in [0x140f:0x1506] do
    if ServicePilotEnter.check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated staging byte at {i}")
  IO.println "PASS: guest staging through resume jump, 247 mutation controls"
  unless ServicePilotStart.check b do throw (IO.userError "unexpected supervisor routing")
  for (start,stop) in [(0x13a7,0x13d6),(0x13da,0x13f3),(0x13f7,0x140f),(0x15f9,0x1601),
      (0x19009,0x19029)] do
    for i in [start:stop] do
      if ServicePilotStart.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated supervisor routing byte at {i}")
  IO.println "PASS: probe and controller routing, 136 mutation controls"
  unless ServicePilotConsole.check b do throw (IO.userError "unexpected diagnostic template")
  for (start,stop) in [(0x1601,0x1629),(0x1633,0x1664),(0x17c0,0x17e1)] do
    for i in [start:stop] do
      if ServicePilotConsole.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated diagnostic at {i}")
  IO.println "PASS: terminal diagnostics, 122 mutation controls"
  unless ServicePilotWipe.check b do throw (IO.userError "unexpected terminal wipe")
  for (start,stop) in [(0x1629,0x1630),(0x1664,0x1669),(0x18000,0x18090)] do
    for i in [start:stop] do
      if ServicePilotWipe.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated terminal wipe at {i}")
  IO.println "PASS: terminal wipe, readback and exit, 156 mutation controls"
  unless ServicePilotTerminal.check b do throw (IO.userError "unexpected end_service guards")
  for i in [0x151d:0x157b] do
    if ServicePilotTerminal.check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated terminal guard at {i}")
  IO.println "PASS: terminal guards, 94 mutation controls"
  unless ServicePilotReturn.check b do throw (IO.userError "unexpected post-reset path")
  for i in [0x15a4:0x15f9] do
    if ServicePilotReturn.check (b.set! i (b[i]! ^^^ 1)) then
      throw (IO.userError s!"accepted mutated cleanup or return at {i}")
  IO.println "PASS: arena scan, frame erase and caller return, 85 mutation controls"
  unless ServicePilotReset.initialCheck b do throw (IO.userError "unexpected initial reset setup")
  for (start,stop) in [(0x1116,0x111b),(0x1383,0x13a7)] do
    for i in [start:stop] do
      if ServicePilotReset.initialCheck (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated initial reset at {i}")
  IO.println "PASS: startup service and initial reset CALL, 41 mutation controls"
  unless ServicePilotReset.check b do throw (IO.userError "unexpected reset setup or routine")
  for (start,stop) in [(0x157b,0x15a4),(0x16c0,0x1724)] do
    for i in [start:stop] do
      if ServicePilotReset.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated reset path at {i}")
  IO.println "PASS: stack switch, reset CALL and generated reset, 141 mutation controls"
  unless ServicePilotHandler.check b do throw (IO.userError "unexpected handler or trace")
  for (start,stop) in [(0x1239,0x1307),(0x1506,0x151d)] do
    for i in [start:stop] do
      if ServicePilotHandler.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated handler or trace at {i}")
  IO.println "PASS: interrupt handler and trace, 229 mutation controls"
  unless ServicePilotIDT.check b do throw (IO.userError "unexpected interrupt setup or stubs")
  for (start,stop) in [(0x107d,0x10c9),(0x1125,0x113e),(0x20ae,0x20b8),(0x3208,0x3210),
      (0x3808,0x3810),(0x3818,0x3820),(0x1223,0x123a)] do
    for i in [start:stop] do
      if ServicePilotIDT.check (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated IDT or stub byte at {i}")
  -- The gate writer replaces each low half before delivery. Its initial
  -- bytes must not be a hidden precondition for selecting these gates.
  for start in [0x3200,0x3800,0x3810] do
    for i in [start:start+8] do
      unless ServicePilotIDT.check (b.set! i (b[i]! ^^^ 1)) do
        throw (IO.userError s!"required overwritten IDT byte at {i}")
  IO.println "PASS: IDT and three stubs, 158 changes refused, 24 overwritten bytes tolerated"
  let fault := fun image =>
    ServicePilotIDT.target image 14 false == some ServicePilotFaultVector.site &&
    ServicePilotIDT.target image 14 true == none &&
    ServicePilotFaultVector.decode image ServicePilotFaultVector.site == some (14, 0x100239)
  unless fault b do throw (IO.userError "unexpected #PF gate or linked stub")
  for (start,stop) in [(0x1778,0x177c),(0x30e8,0x30f0),(0x11bb,0x11bf)] do
    for i in [start:stop] do
      if fault (b.set! i (b[i]! ^^^ 1)) then
        throw (IO.userError s!"accepted mutated #PF gate input or stub byte at {i}")
  for i in [0x30e0:0x30e8] do
    unless fault (b.set! i (b[i]! ^^^ 1)) do
      throw (IO.userError s!"required overwritten #PF gate byte at {i}")
  IO.println "PASS: #PF gate and linked stub, 16 changes refused, 8 overwritten bytes tolerated"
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
