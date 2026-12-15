import Lean
import FormLang.Architecture.ServicePilotEntryLink
import FormLang.Architecture.ServicePilotLoopTargets
import FormLang.Architecture.ServicePilotMode
import FormLang.Architecture.ServicePilotPairedSite
import FormLang.Architecture.ServicePilotPitDeadline
import FormLang.Architecture.ServicePilotRawDenied
import FormLang.Architecture.ServicePilotTlbFill
import FormLang.Architecture.ServicePilotTokenStore
import FormLang.Architecture.ServicePilotAckBoundary
import FormLang.Architecture.ServicePilotStoppedCases
import FormLang.Architecture.ServicePilotStoppedCapture
import FormLang.Architecture.ServicePilotCutRegression
import FormLang.Architecture.ServicePilotTickExamples
import FormLang.Architecture.ServicePilotTickFailure
import FormLang.Architecture.ServicePilotTickSelect
import FormLang.Architecture.ServicePilotStreamFinite
import FormLang.Architecture.ServicePilotStreamInput
import FormLang.Architecture.ServicePilotStreamReply
import FormLang.Architecture.ServicePilotProbeRefusal
import FormLang.Architecture.ServicePilotFaultExample

/-! Development pilot only. Audit the entire imported pilot graph rather
than a selection of end theorems. In particular, this includes private
lemmas, premises, computed checks, fixtures and negative results. Missing
imports fail the check even if a stale olean remains on disk. This is not
a check that the hypotheses of these theorems hold on a physical machine. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut modules : NameSet := {}
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "FormLang.Architecture.ServicePilot" then
      modules := modules.insert mod
      for root in data.constNames do
        decls := decls + 1
        for ax in ← collectAxioms root do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unexpected axiom {ax} in {root} from {mod}"
  let mut files : Nat := 0
  for entry in ← (System.FilePath.mk "FormLang/Architecture").readDir do
    if entry.fileName.startsWith "ServicePilot" && entry.fileName.endsWith ".lean" then
      let some stem := entry.path.fileStem | throwError m!"invalid source path {entry.path}"
      let mod := Name.str `FormLang.Architecture stem
      unless modules.contains mod do
        throwError m!"pilot audit missing {mod}, import it or its caller in PilotAudit.lean"
      files := files + 1
  unless files > 0 && decls > 0 do throwError "pilot dependencies missing"
  logInfo m!"Pilot: audited {decls} declarations across {files} source modules"
