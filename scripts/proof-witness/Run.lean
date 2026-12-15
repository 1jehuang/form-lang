import FormLang.Architecture.ServicePlatformOnline

/-! Execute the whole paired projection, starting with the supplied
unmodified file. The actual runner takes an instruction budget, not a poll
plan. This test does not validate the host or CPU. -/
open FormLang.Architecture FormLang.Backend.X64StagedRun
open ServicePlatformOnline (meter run)

#print axioms ServicePlatformOnline.execute
#print axioms ServicePlatformOnline.run_eq
#print axioms ServicePlatformOnline.ready
#print axioms ServicePlatformTemplateRun.execute

private def checkPortOrder (log : List BootSerialReturn.Event) : IO Unit := do
  let expected : List BootSerialReturn.Event :=
    (wire.flatMap fun b => [.rd 0x3fd, .wr 0x3f8 b.toNat]) ++ [.wr 0xf4 16]
  unless decide (log = expected) do
    throw (IO.userError "unexpected first-ready port order")
  let rd :: wr :: rest := log | throw (IO.userError "missing initial port pair")
  let swapped := wr :: rd :: rest
  unless swapped.length == log.length && ServicePortLog.writes swapped == ServicePortLog.writes log &&
      !decide (swapped = expected) do
    throw (IO.userError "port order negative control failed")
  IO.println "PASS: 119 first-ready RD/WR pairs then debug OUT, initial swap rejected with identical writes and length"

#print axioms checkPortOrder

private def check (template : ByteArray) : IO Unit := do
  let env := ServicePlatformBootReady.world (fun _ => 0) FormLang.Sys.X86Trap.u0 id (fun _ => 32)
  let w := {env with file := template}
  let some ((s,rs),left) := meter w 28886
    | throw (IO.userError "metered run refused the supplied template")
  let uart := ServicePortLog.writes s.log
  let status := 2*s.x.r 0+1
  unless left == 0 && s.pc == 0x10106a && status == 33 && s.reads == 119 && rs.isEmpty &&
      s.log.length == 239 && s.log.getLast? == some (.wr 0xf4 16) && uart == wire do
    throw (IO.userError "unexpected terminal state, traffic or wire")
  checkPortOrder s.log
  -- Cross-check the charge independently, only after observing OUT.
  let some (j,n,l,i) := ServicePlatformPaidSerial.plan w.lsr 119
    | throw (IO.userError "no matching serial plan")
  let total := ServicePlatformBoot.charged w.s.length n l i
  unless j == s.reads && total == 28886 do throw (IO.userError "unexpected replay charge")
  let release := ServiceCertificate.released (ServicePlatformTemplate.prepare template)
  unless release status uart == some (some 42, some 255) &&
      (release 35 uart).isNone && (release status uart.dropLast).isNone &&
      (release status (uart ++ [0])).isNone do throw (IO.userError "host release mismatch")
  IO.println s!"PASS: original ELF to debug OUT, {total} projected steps, {j} polls, status {status}, replies 42/255"
  if (meter w 28885).isSome then throw (IO.userError "early debug OUT")
  IO.println "PASS: one instruction short refused, exact fuel exhausted at the first OUT"
  -- This changed byte would be overwritten by staging. It must be checked first.
  let damaged := template.set! 0x8000 (template[0x8000]! ^^^ 1)
  if (run {w with file := damaged} 119).isSome || (run {w with s := w.s.drop 1} 119).isSome ||
      (run {w with mode := {w.mode with cpl := 3}} 119).isSome || (run w 118).isSome ||
      (run {w with lsr := fun _ => 0} 1024).isSome then
    throw (IO.userError "invalid admission or polling budget accepted")
  IO.println "PASS: erased input byte, short schedule, wrong CPL, short and stalled polling, wrong status and wire length"

#print axioms check
#eval show IO Unit from do
  let some path ← IO.getEnv "FORM_PROOF_IMAGE" | throw (IO.userError "missing FORM_PROOF_IMAGE")
  check (← IO.FS.readBinFile path)
