import Lean
import FormLang.Stage2.NativeCheckedHandoff
import FormLang.Stage2.NativeInputHandoff
import FormLang.Stage2.NativeTranslation
import FormLang.Stage2.NativeDelivery
import FormLang.Stage2.HostPath
import FormLang.Stage2.AffineGuest
import FormLang.Stage2.LogicLedger
import FormLang.Stage2.NamedScalar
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

/-! Audit every declaration in the imported FormLang modules, including private
helpers. This checks axiom dependencies, not the scope of a theorem's statement. -/
open Lean in
run_meta do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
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
