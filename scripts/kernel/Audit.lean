import Lean
import FormLang.Architecture.ServiceResidentReuse
import FormLang.Architecture.ServiceResidentRoster
import FormLang.Architecture.ServiceResidentExamples
import FormLang.Architecture.ServiceResidentInvoice
import FormLang.Architecture.ServiceResidentWorkload
import FormLang.Architecture.ServiceResidentSwitchCount
import FormLang.Architecture.ServiceResidentWipeBound
import FormLang.Sys.KReadyProgressScan
import FormLang.Sys.KResidentRate
import FormLang.Machine.FullImage
import FormLang.Machine.ExecProof
import FormLang.Machine.NaturalTrace

/-! Fail closed on any missing source import, stale module or unexpected
axiom. Audit every declaration in the resident closure, including private
helpers, negative examples and witnesses. This checks the dependencies of
the proofs, not whether the machine satisfies their premises. -/
open Lean in
run_meta do
  let env ← getEnv
  if env.header.moduleNames.contains `FormLang.Sys.Core then
    throwError "resident proof closure imported the retired kernel builder"
  let families := #[ (`FormLang.Architecture, "ServiceResident"), (`FormLang.Sys, "KReady"),
    (`FormLang.Sys, "KResident"), (`FormLang.Sys, "KServiceRecovery") ]
  let mut modules : NameSet := {}
  let mut decls := 0
  let mut sources := 0
  for (ns,stem) in families do
    let dir := System.FilePath.mk (ns.toString.replace "." "/")
    let mut files := 0
    for entry in ← dir.readDir do
      if entry.fileName.startsWith stem && entry.fileName.endsWith ".lean" then
        let some name := entry.path.fileStem | throwError m!"bad source path {entry.path}"
        let mod := Name.str ns name
        unless env.header.moduleNames.contains mod do
          throwError m!"resident audit missing {mod}, import it or its caller in Audit.lean"
        modules := modules.insert mod
        files := files + 1
    unless files > 0 do throwError m!"no {ns}.{stem} sources"
    sources := sources + files
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if families.any (fun (ns,stem) => mod.toString.startsWith (ns.toString ++ "." ++ stem)) then
      unless modules.contains mod do throwError m!"no resident source for loaded module {mod}"
    -- NativeAudit inventories the entire machine tree, including the Linux
    -- host and RV64 backends. Here include the linked supervisor and leaves.
    if (`FormLang.Machine).isPrefixOf mod then
      modules := modules.insert mod
      sources := sources + 1
    if modules.contains mod then
      for root in data.constNames do
        decls := decls + 1
        for ax in ← collectAxioms root do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unexpected axiom {ax} in {root} from {mod}"
  unless decls > 0 do throwError "empty resident audit"
  logInfo m!"Resident: audited {decls} declarations across {sources} source modules"

-- Prevent a new target-success or execution-trace premise at the gate.
open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (w : EndToEnd.World) (n : Nat) :
    FullImage.Through f k w (Preflight.first f k (SourceClock.sampled f k w) n).index :=
  ((FullImage.verified ok).bounded w n).2.2

open FormLang.Machine in
example {i f k} (ok : Kernel.admit i f = .ok k) (w : EndToEnd.World)
    (safe : FullImage.Safe f k w) (n : Nat) : FullImage.Through f k w n :=
  (FullImage.verified ok).running w safe n
