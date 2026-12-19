import Lean
import FormLang.Stage2.NativeCheckedHandoff
import FormLang.Stage2.NativeInputHandoff
import FormLang.Stage2.NativeTranslation
import FormLang.Stage2.NativeDelivery
import FormLang.Stage2.LinuxStartToolchain
import FormLang.Stage2.LinuxExecVerified
import FormLang.Stage2.LinuxStartThreshold
import FormLang.Stage2.ProofVectorLiveFrame
import FormLang.Stage2.ModuleGuestDecideWireLimit
import FormLang.Stage2.NativePayloadRejectCheck
import FormLang.Stage2.NativeLiveCold
import FormLang.Stage2.ProofBudgetPipeline
import FormLang.Stage2.SimdGuestDecisionCases
import FormLang.Stage2.ImportsGuest
import FormLang.Stage2.HostPortResetAt
import FormLang.Stage2.HostedCompileIssue
import FormLang.Stage2.HostedDriverDiagnosticSafe
import FormLang.Stage2.TermOpaque
import FormLang.Stage2.TermOpenAlgebraInstance
import FormLang.Stage2.TermUniverseBoundary
import FormLang.Stage2.TermUniverseInversion
import FormLang.Stage2.TermUniverseLevels
import FormLang.Stage2.TermUniverseShell
import FormLang.Stage2.TermUniverseModel
import FormLang.Stage2.HostPath
import FormLang.Stage2.AffineGuest
import FormLang.Stage2.LogicLedger
import FormLang.Stage2.NamedScalar
import FormLang.Stage2.AffineSourceTests
import FormLang.Stage2.LogicSourceTests
import FormLang.Stage2.TermSourceExamples
import FormLang.Stage2.TermCompact
import FormLang.Stage2.NamedParse
import FormLang.Stage2.NamedControlExamples
import FormLang.Stage2.NativeReject
import FormLang.Stage2.LinuxFileWrite
import FormLang.Stage2.ProofVectorReceipt
import FormLang.Stage2.ProofFile
import FormLang.Stage2.ProofInboxExamples
import FormLang.Stage2.ProofLogicGuestTests
import FormLang.Stage2.LogicGuestTests
import FormLang.Stage2.LinuxPack
import FormLang.Stage2.ProofNamed
import FormLang.Stage2.ProofAffine
import FormLang.Stage2.ProofHostResult
import FormLang.Stage2.HostPortSyscall
import FormLang.Stage2.ProofUnified
import FormLang.Stage2.ProofDriverExamples
import FormLang.Stage2.ProofRealizerExamples
import FormLang.Stage2.LogicPreflightTests
import FormLang.Stage2.LogicRadixGuestSemantics
import FormLang.Stage2.LogicTacticGuestFetched
import FormLang.Stage2.TermModelExamples
import FormLang.Stage2.TermHeapBeta
import FormLang.Stage2.TermHeapGCExamples
import FormLang.Stage2.TermAlgebraOrdered
import FormLang.Simd.VectorMixedCases
import FormLang.Stage2.SysRecords
import FormLang.Simd.VectorPatch
import FormLang.Simd.VectorPlanBody
import FormLang.Simd.VectorPlanControl
import FormLang.Simd
import FormLang.Simd.Rvv
import FormLang.Simd.Relocation
import FormLang.Stage2.NativeRelocationExit
import FormLang.Stage2.NativeBranchBounds
import FormLang.Stage2.NativePatchProof
import FormLang.Stage2.NativeElfProof
import FormLang.Stage2.NativeLoopExit
import FormLang.Stage2.NativeLiteralRun
import FormLang.Stage2.ResourcePipeline
import FormLang.Stage2.SysReloc
import FormLang.Stage2.Artifact
import FormLang.Backend.Rv64ExecutionTranslator
import FormLang.Sys.Release
import FormLang.Backend.X64Fetched
import FormLang.Machine.RVCold
import FormLang.Machine.NaturalTrace
import FormLang.Machine.Generated
import FormLang.Machine.ObjectGenerated
import FormLang.Machine.ArenaGenerated
import FormLang.Machine.PagedUser
import FormLang.Machine.LiveHost
import FormLang.Machine.ExecProof
import FormLang.Machine.Platform
import FormLang.Machine.LiveImage
import FormLang.Machine.ObjectProgress
import FormLang.Machine.RVProgress

/-! Audit every declaration in the imported FormLang modules, including private
helpers. This checks axiom dependencies, not the scope of a theorem's statement. -/
open Lean in
run_meta do
  let env ← getEnv
  -- Do not leave a machine checker or proof outside the audited closure.
  let mut machine : NameSet := {}
  for entry in ← (System.FilePath.mk "FormLang/Machine").readDir do
    if entry.fileName.endsWith ".lean" then
      let some stem := entry.path.fileStem | throwError m!"bad machine path {entry.path}"
      let mod := Name.str `FormLang.Machine stem
      unless env.header.moduleNames.contains mod do throwError m!"machine audit missing {mod}"
      machine := machine.insert mod
  unless !machine.isEmpty do throwError "no machine sources found"
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`FormLang.Machine).isPrefixOf name && !machine.contains name then
      throwError m!"missing source for machine module {name}"
    if `FormLang |>.isPrefixOf name then
      modules := modules + 1
      for root in data.constNames do
        decls := decls + 1
        for ax in ← collectAxioms root do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError m!"unapproved axiom {ax} in {root} from {name}"
  unless modules > 0 && decls > 0 do throwError "no compiler dependencies found"
  logInfo m!"Native bootstrap: audited {decls} declarations across {modules} FormLang modules"

-- Fail if a future statement change reintroduces a checked-trace premise.
open FormLang.Stage2.NativeBootstrap in
example (first second : Nat) : TwoGenerations first second := self_hosted first second

-- No clean-RAM premise, presumed checker return or separately supplied
-- transcript may justify a destination. These are the post-call words of
-- the cold caller, not a proof of the extended frontend's admission test.
open FormLang.Stage2 in
example {seed fuel p s t e} (call : HostedCompile.Judged seed fuel p s t e)
    (ok : t.mem 75 = 0) {r : Nat} (hr : r ≤ 26) :
    t.mem (12020 + r) = 2 ↔
      (∃ k < e.before 12003 / 4, e.before (e.before 12002 + 1 + 4*k) = r) ∧
      ∃ j ∈ (ProofDriver.run e.before (ProofDriver.Budget.ports seed fuel)).seen,
        j.kind = 5 ∧ ProofDriver.parsed e.before (ProofDriver.Budget.ports seed fuel) j
          (ProofDriver.src j + 2) = r := (call.receipts ok).written_iff hr

-- No successful compilation, checker bit, transcript or installed file
-- may be assumed at the artifact boundary. Keep machine and OS contracts
-- separate from acceptance, including on the vector branch.
open FormLang.Stage2 FormLang.Stage2.ProofGate FormLang.Stage2.ProofGate.Toolchain in
example (b : Scalar.Host) (v : HostPort.Window) (boot : Vector.Boot b v)
    (calls : Toolchain.Services b v) (target : Target b v) :
    Survey b.seed b.reads ∧ ∃ after, Toolchain.Outcome b v after ∧
      (after.1 = false → ∀ s, Scalar.Argument b s → b.read after s = b.read b.unchanged s) ∧
      (after.1 = true → ∃ s file d c, Toolchain.Installed b v after s file d c ∧
        Claims.{0} true d.files d.plan d.snapshot (d.evidence b) ∧ Cold.{0} b d file) :=
  Toolchain.end_to_end boot calls target

-- The ordinary Linux path starts at argv. Neither the compiler verdict, a
-- checked service transcript, the candidate, nor a return from an unmeasured
-- proof may become an input. Installation still uses the explicit OS model.
open FormLang.Stage2 FormLang.Stage2.LinuxStart in
example {j : HostedDriver.Build} {w : HostPort.Window} {prog : Artifact.Bytes}
    {x : LinuxExec.State} (boot : Setup j w prog x) : Incomplete j w prog x ∨
    ∃ final k logs, Completed.{0} j w prog x final k logs := boot.process

-- Neither a successful load nor a parsed plan may enter the production
-- statement. The file and plan indices are chosen by the computation.
open FormLang.Stage2 FormLang.Stage2.LinuxStart in
example {j : HostedDriver.Build} {w : HostPort.Window} {prog : Artifact.Bytes}
    {x : LinuxExec.State} (boot : Machine j w prog x) :
    (HostedCompile.admission j.input = none ∧ ∃ final k logs,
      FailureHistory j w prog x final k logs ∧ EarlyReport j w prog x final k logs) ∨
    ∃ files p, HostedCompile.admission j.input = some p ∧ Setup (indexed j files p) w prog x ∧
      Audited.{0} (indexed j files p) w prog x := boot.toolchain

-- In particular the observed exit/rename equivalence requires no OS
-- premise. Interpreting the bytes of a write needs the storage contract.
open FormLang.Stage2 FormLang.Stage2.LinuxStart FormLang.Stage2.HostedFile.Journal in
example {j w d e prog x final k logs pre ev snap file rs}
    (run : @Issued.{0} j w d e prog x final k logs pre ev snap file rs) :
    ((final.reg .rdi).toNat = 0 ↔ renamed (exchanges rs) = true) ∧
      Delivery j e.host final ev snap file rs := ⟨run.success,run.delivery⟩

#print axioms FormLang.Stage2.LinuxExec.verified_stage
#print axioms FormLang.Stage2.LinuxExec.verified_self
#print axioms FormLang.Stage2.LinuxStart.ordinary_process
#print axioms FormLang.Stage2.LinuxStart.Machine.toolchain
#print axioms FormLang.Stage2.LinuxStart.Machine.same_measurement
#print axioms FormLang.Stage2.LinuxStart.Incomplete.interrupted
#print axioms FormLang.Stage2.ProofGate.Port.FirstCall.diagnosis
#print axioms FormLang.Stage2.ProofGate.Port.Direct.overrun
#print axioms FormLang.Stage2.LinuxStart.Decided.rebudget
#print axioms FormLang.Stage2.LinuxStart.Setup.threshold
#print axioms FormLang.Stage2.LinuxStart.Threshold.canComplete_iff
#print axioms FormLang.Stage2.LinuxStart.Threshold.positive
#print axioms FormLang.Stage2.ModuleGuest.Wire.separator_limit
#print axioms FormLang.Stage2.LinuxStart.Reads.occurrence
#print axioms FormLang.Stage2.HostedCompile.EarlyFiles.traces
#print axioms FormLang.Stage2.HostedCompile.SourceAt.body
#print axioms FormLang.Stage2.HostedCompile.InputTrace.probed
#print axioms FormLang.Stage2.HostedFile.Journal.Publication.create_origin
#print axioms FormLang.Stage2.HostedFile.Journal.Publication.storage
#print axioms FormLang.Stage2.HostedFile.Journal.Publication.write_at
#print axioms FormLang.Stage2.HostedFile.Journal.Publication.success_effects
#print axioms FormLang.Stage2.LinuxStart.Completed.journal
#print axioms FormLang.Stage2.LinuxStart.Issued.inputs
#print axioms FormLang.Stage2.LinuxStart.Issued.at_prefix
#print axioms FormLang.Stage2.LinuxStart.Issued.final_state
#print axioms FormLang.Stage2.LinuxStart.Issued.consume
#print axioms FormLang.Stage2.LinuxStart.Issued.delivery
#print axioms FormLang.Stage2.LinuxStart.Issued.truth
#print axioms FormLang.Stage2.LinuxStart.installed_truth_of_bounds
#print axioms FormLang.Stage2.TermKernel.CardinalCuts.sizes_iff
#print axioms FormLang.Stage2.ProofVector.Live.prefix_frame
#print axioms FormLang.Stage2.ProofVector.Live.halt_iff
#print axioms FormLang.Stage2.LinuxStart.Setup.process
#print axioms FormLang.Stage2.LinuxStart.Incomplete.request
#print axioms FormLang.Stage2.LinuxStart.Incomplete.reads
#print axioms FormLang.Stage2.LinuxStart.Command.history
#print axioms FormLang.Stage2.LinuxStart.Completed.installed
#print axioms FormLang.Stage2.LinuxStart.Submission.projection
#print axioms FormLang.Stage2.LinuxStart.Submission.substitutions
#print axioms FormLang.Stage2.HostedCompile.file_at
#print axioms FormLang.Stage2.HostedCompile.Transaction.link
#print axioms FormLang.Stage2.HostedDriver.Motion.stdout
#print axioms FormLang.Stage2.HostedDriver.Motion.stderr
#print axioms FormLang.Stage2.NativeLive.valid_bit
#print axioms FormLang.Stage2.NativeTrapRun.Runnable.live_data
#print axioms FormLang.Stage2.NativeBootstrap.read_build_live_data
#print axioms FormLang.Stage2.NativeFetch.production
#print axioms FormLang.Stage2.NativeFetch.halt_iff
#print axioms FormLang.Stage2.NativeFetch.Run.at_step
#print axioms FormLang.Stage2.NativeFetch.execute_bit
#print axioms FormLang.Stage2.TermKernel.exists_neutralOrder
#print axioms FormLang.Stage2.TermKernel.Sizes.interpretation
#print axioms FormLang.Stage2.TermKernel.Sizes.exists_model

#print axioms FormLang.Stage2.NativeBootstrap.self_hosted
#print axioms FormLang.Stage2.NativeBootstrap.compile_file
#print axioms FormLang.Stage2.NativeBootstrap.compile_faithful
#print axioms FormLang.Stage2.NativeBootstrap.payload_halts_iff
#print axioms FormLang.Stage2.NativeBootstrap.physical_halts_iff
#print axioms FormLang.Stage2.NativeBootstrap.application_correct
#print axioms FormLang.Stage2.NativeBootstrap.admitted_protected
#print axioms FormLang.Stage2.NativeBootstrap.self_avoids_uart
#print axioms FormLang.Stage2.NativeBootstrap.compile_snapshot
#print axioms FormLang.Stage2.NativeBootstrap.read_build_run
#print axioms FormLang.Stage2.NativeBootstrap.reject_snapshot
#print axioms FormLang.Stage2.HostFile.read_exact
#print axioms FormLang.Stage2.HostFile.install_exact
#print axioms FormLang.Stage2.HostPath.publish_success
#print axioms FormLang.Stage2.AffineCheck.checkFrame_rv64
#print axioms FormLang.Stage2.AffineGuest.verdict_iff
#print axioms FormLang.Stage2.AffineGuest.run_rv64
#print axioms FormLang.Stage2.LogicLedger.module_sound
#print axioms FormLang.Stage2.NamedScalar.sysA_form
#print axioms FormLang.Stage2.NamedScalar.sysA_faithful
#print axioms FormLang.Simd.Relocation.control_step
#print axioms FormLang.Stage2.NativeBootstrap.machine_file
#print axioms FormLang.Stage2.NativeFileProtocol.checked_exact
#print axioms FormLang.Stage2.NativeBootstrap.checked_reboot
#print axioms FormLang.Stage2.NativePhysical.input_entry
#print axioms FormLang.Simd.run_success_iff
#print axioms FormLang.Simd.Rvv.roundtrip
#print axioms FormLang.Simd.Rvv.rvword_lane
#print axioms FormLang.Simd.Rvv.word_guard_iff_mapped
#print axioms FormLang.Simd.Relocation.VectorPlan.compact_iff_edges
#print axioms FormLang.Simd.VectorPatch.packed_execution
#print axioms FormLang.Simd.VectorPatch.execute_initialized_block

-- Source-bound receipts, publication and the installed consumer. Keep these
-- names explicit as well as checking all private helpers in the import cone.
#print axioms FormLang.Stage2.ProofInbox.load_world
#print axioms FormLang.Stage2.ProofImports.resolve_iff
#print axioms FormLang.Stage2.ProofSource.Planned.required
#print axioms FormLang.Stage2.ProofSource.Planned.use_before
#print axioms FormLang.Stage2.ProofGate.Passed.wire
#print axioms FormLang.Stage2.ProofGate.Passed.logical
#print axioms FormLang.Stage2.ProofGate.Passed.equation
#print axioms FormLang.Stage2.ProofGate.Passed.term
#print axioms FormLang.Stage2.ProofGate.Passed.elaborated
#print axioms FormLang.Stage2.TermSource.Parsed.quoted
#print axioms FormLang.Stage2.TermKernel.verifyWith_consistent
#print axioms FormLang.Stage2.TermKernel.verifyWith_semantic
#print axioms FormLang.Stage2.TermMemo.Run.erase
#print axioms FormLang.Stage2.TermCompact.collect_spec
#print axioms FormLang.Stage2.TermCompact.History.hit
#print axioms FormLang.Stage2.AffineSource.accepted_rv64
#print axioms FormLang.Stage2.NamedParse.compile_rv64
#print axioms FormLang.Stage2.ProofGate.replay_iff
#print axioms FormLang.Stage2.ProofGate.before_stage
#print axioms FormLang.Stage2.ProofGate.execute
#print axioms FormLang.Stage2.ProofGate.reject
#print axioms FormLang.Stage2.ProofGate.execute_affine
#print axioms FormLang.Stage2.ProofGate.named_build
#print axioms FormLang.Stage2.ProofGate.named_correct
#print axioms FormLang.Stage2.ProofGate.verify_iff
#print axioms FormLang.Stage2.ProofGate.receipt_iff
#print axioms FormLang.Stage2.ProofGate.receipt_unique
#print axioms FormLang.Stage2.ProofGate.receipt_live
#print axioms FormLang.Stage2.NativeBootstrap.read_build_live
#print axioms FormLang.Stage2.NativeBootstrap.Application.reflect_trace
#print axioms FormLang.Stage2.LinuxSeed.verified_extract
#print axioms FormLang.Stage2.LinuxSeed.verified_source
#print axioms FormLang.Stage2.LinuxSeed.verified_programs
#print axioms FormLang.Stage2.LinuxSeed.shared_code
#print axioms FormLang.Stage2.ProofGate.checkedBuild_iff
#print axioms FormLang.Stage2.LinuxPort.execute
#print axioms FormLang.Stage2.LinuxFile.read_refines
#print axioms FormLang.Stage2.LinuxFile.publish_refines
#print axioms FormLang.Stage2.ProofGate.Prepared.decide
#print axioms FormLang.Stage2.HostedProof.execute
#print axioms FormLang.Stage2.HostedProof.Receipts.written_iff
#print axioms FormLang.Stage2.HostedProof.Receipts.image_iff
#print axioms FormLang.Stage2.ProofGate.Port.Native.receipts
#print axioms FormLang.Stage2.HostedCompile.Judged.receipts
#print axioms FormLang.Stage2.ProofGate.Port.Native.coverage
#print axioms FormLang.Stage2.ProofGate.Toolchain.Checked.failure
#print axioms FormLang.Stage2.ProofGate.Toolchain.Outcome.consumed
#print axioms FormLang.Stage2.ProofGate.Toolchain.end_to_end
#print axioms FormLang.Machine.LiveHost.execute
#print axioms FormLang.Backend.X64.Fetched.object_sysv
#print axioms FormLang.Machine.Target.checked
#print axioms FormLang.Machine.Target.rv64
#print axioms FormLang.Machine.RVCold.rv64
#print axioms FormLang.Machine.Target.sysv
#print axioms FormLang.Machine.Target.arena
#print axioms FormLang.Machine.Arena.checked
#print axioms FormLang.Machine.Arena.sysv
#print axioms FormLang.Machine.ArenaGenerated.writes
#print axioms FormLang.Machine.ArenaGenerated.sysv
#print axioms FormLang.Machine.ObjectGenerated.writes
#print axioms FormLang.Machine.ObjectGenerated.sysv
#print axioms FormLang.Machine.NaturalTrace.sysv
#print axioms FormLang.Machine.VectorBoot.cold
#print axioms FormLang.Machine.ScalarWords.accepted
#print axioms FormLang.Machine.VectorGenerated.emitted
#print axioms FormLang.Machine.Generated.issued
#print axioms FormLang.Machine.Generated.checkedBuild
#print axioms FormLang.Machine.Generated.end_to_end
#print axioms FormLang.Machine.ExecUnits.source
#print axioms FormLang.Machine.ExecGlobals.loaded
#print axioms FormLang.Machine.ExecWindows.labels
#print axioms FormLang.Machine.ExecLink.covered
#print axioms FormLang.Machine.ExecLink.execution
#print axioms FormLang.Machine.RowSite.Ordered.siteAt
#print axioms FormLang.Machine.KernelOrder.rowAt
#print axioms FormLang.Machine.Kernel.binding
#print axioms FormLang.Machine.Kernel.Certified.covered
#print axioms FormLang.Machine.Supervisor.fault
#print axioms FormLang.Machine.Supervisor.step
#print axioms FormLang.Machine.EndToEnd.execute
#print axioms FormLang.Machine.EndToEnd.forever
#print axioms FormLang.Machine.TraceObservation.user
#print axioms FormLang.Machine.TraceObservation.divide
#print axioms FormLang.Machine.Preflight.frontier
#print axioms FormLang.Machine.Preflight.complete
#print axioms FormLang.Machine.StackBound.paid
#print axioms FormLang.Machine.Ranked.first
#print axioms FormLang.Machine.Ranked.execution
#print axioms FormLang.Machine.Running.checked
#print axioms FormLang.Machine.Running.execution
#print axioms FormLang.Machine.UserWalk.walk_iff
#print axioms FormLang.Machine.PagedUser.fixed
#print axioms FormLang.Machine.PagedUser.execution
#print axioms FormLang.Machine.ObjectProgress.progress
#print axioms FormLang.Machine.ObjectProgress.runtime
#print axioms FormLang.Machine.ObjectProgress.divergence
#print axioms FormLang.Machine.RVProgress.stops_or_long_run
#print axioms FormLang.Machine.RVProgress.exact_ram_run_of_no_end
#print axioms FormLang.Machine.PrefixClosed.refused
#print axioms FormLang.Machine.UserWriteAtomic.first_denied
#print axioms FormLang.Machine.TickCoverage.at_tick
#print axioms FormLang.Machine.TerminalReflection.reflect
#print axioms FormLang.Machine.IOTrace.agreement
#print axioms FormLang.Machine.FullImage.verified
#print axioms FormLang.Machine.DepthGraph.sound
#print axioms FormLang.Machine.StackBound.accounted
#print axioms FormLang.Machine.VirtualDelivery.exact_delivery
#print axioms FormLang.Machine.Platform.execution
#print axioms FormLang.Machine.RankStep.prefix_ok
#print axioms FormLang.Machine.RankCheck.check_iff
#print axioms FormLang.Machine.ZoneTick.bounded
#print axioms FormLang.Machine.LiveImage.result
#print axioms FormLang.Machine.LiveImage.end_to_end
