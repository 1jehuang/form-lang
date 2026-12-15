import FormLang.Architecture.BootInputWitness
import FormLang.Backend.X64StagedRun

/-!
Static observation only. From the repository root with the paired template:
  lake build FormLang.Architecture.BootInputWitness FormLang.Backend.X64StagedRun
  scripts/check-proof.py scripts/proof-witness/Check.lean
The Lean evaluator reads the ELF once as data. No file is patched on disk.
-/
open FormLang.Architecture FormLang.Architecture.BootInputWitness
open FormLang.Backend.X64 FormLang.Sys.KBootPages

#print axioms validate_iff
#print axioms reject_gas

-- The same 259 little-endian words as scripts/serverless/paired.py:encode
-- for a one-byte program with gas 1. All high bytes and padding are zero.
private def stage (b : ByteArray) (t : Tenant) (arg op : UInt8) : ByteArray :=
  let off := Placement.fileBase t
  let record : ByteArray := ⟨Array.replicate (259 * 8) 0⟩
  let record := (((record.set! 0 arg).set! 8 1).set! 16 1).set! 24 op
  b.extract 0 off ++ record ++ b.extract (off + record.size) b.size

private def reject (b : ByteArray) (off : Nat) (name : String)
    (gate : ByteArray → Bool) : IO Unit := do
  let changed := b.set! off (b[off]! ^^^ 1)
  if gate changed || validate changed then
    throw <| IO.userError s!"unexpected acceptance: {name} at {off}"

#eval show IO Unit from do
  let path := (← IO.getEnv "FORM_PROOF_IMAGE").getD ".lake/serverless/paired.elf"
  let template ← IO.FS.readBinFile path
  unless template.size == 105836 do throw (IO.userError "unexpected paired template size")
  let b := stage (stage template .a 41 1) .b 0 2
  unless template == FormLang.Backend.X64ShippedImage.shipped do
    throw (IO.userError "template differs from the kernel-checked embedded ELF")
  unless b == FormLang.Backend.X64ShippedAccept.staged do
    throw (IO.userError "staged request differs from the kernel-checked image")
  IO.println "PASS: template and staged ELF match both embedded images byte for byte"
  unless b.size == template.size && validate b do
    throw <| IO.userError "staged image failed admission"
  let some bytes := ServiceCapstone.check b | throw (IO.userError "service capstone refused witness")
  unless Receipt.readPair bytes == some (some 42, some 255) do
    throw (IO.userError "wrong wire")
  for off in [0xa028, 0x14028, 0x12018, 0x8010, 0x8019] do
    if (ServiceCapstone.check (b.set! off (b[off]! ^^^ 1))).isSome then
      throw (IO.userError s!"capstone accepted mutated profile at {off}")
  -- A 257th word and upper bits must fail before code reconstruction.
  for off in [0x8009, 0x8011, 0x12009, 0x12011] do
    if (ServiceCapstone.check (b.set! off 1)).isSome then
      throw (IO.userError s!"out-of-bounds word at {off}")
  IO.println s!"PASS: {b.size} bytes, A=(41,[1]), B=(0,[2]), both gas=1"
  for i in [false,true] do
    unless ServiceStart.frameCheck b i do throw (IO.userError "invalid initial frame")
    for k in [0,17,18,19,21] do
      let off := BootInterrupt.frame i + 8*k - 0xff000
      if ServiceStart.frameCheck (b.set! off (b[off]! ^^^ 1)) i then
        throw (IO.userError s!"accepted corrupted initial frame at {off}")
  unless ServiceFinish.status b == some 33 &&
      ServiceFinish.status (b.set! 0x204a 17) == none do
    throw (IO.userError "terminal status mutation did not fail closed")
  IO.println "PASS: both IRET frames and terminal status mutation checks"
  for role in PairedProcedures.roles do
    reject b (PairedProcedures.offset role) "registered SERVICE procedure" PairedImage.accept
  IO.println s!"PASS: rejected mutations at all {PairedProcedures.roles.length} registered procedure offsets"
  reject b 0x1383 "receipt" Receipt.accept
  reject b 0x19034 "shared shim" Guest.Shim.check
  for t in [Tenant.a, .b] do
    let off := Placement.fileBase t
    reject b (off + 8192 + 2029 * 8) "saved R12" (fun x => Placement.layout x t)
    reject b (off + 16) "gas" ServiceCertificate.accept
    reject b (off + 25) "non-byte payload" ServiceCertificate.accept
    -- A different well-formed job is service-valid, but not this witness.
    let changed := b.set! off (b[off]! ^^^ 1)
    unless ServiceCertificate.accept changed && !validate changed do
      throw <| IO.userError s!"request pin failed at {off}"
  IO.println "PASS: linked code, receipt, shim, both layouts, gas, payloads and request pins"
