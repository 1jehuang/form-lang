import Lean
import FormLang.Stage2.PrefixCheck
import FormLang.Sys.CallBound
import FormLang.Sys.Data
import FormLang.Sys.Arena
import FormLang.Sys.WpCtl
import FormLang.Sys.Wp
import FormLang.Sys.ByteMem
import FormLang.Sys.Examples

-- M1 evidence roots, including their transitive dependencies (not a text search).
open Lean FormLang in
run_meta do
  for n in #[``Stage2.SysCompiler.compiler_gen, ``Stage2.pipeline_gen, ``Stage2.pipeline_code,
             ``Stage2.PrefixCheck.records_iff, ``Stage2.PrefixCheck.checked, ``Stage2.PrefixCheck.collision,
             ``Stage2.pipeline_prefix_agreement, ``Stage2.pipeline_reject_suffix,
             ``Stage2.pipeline_reject_trailing, ``Stage2.SysValidate.guard_spec,
             ``Stage2.SysValidate.checkedFrontend_accept,
             ``Stage2.SysValidate.checkedFrontend_reject_isa,
             ``Stage2.ValidationSys.frontend_correct, ``Stage2.SysCodegen.codegen_spec,
             ``Sys.Call.BSteps.bounded, ``Sys.Call.tri_peak,
             ``Sys.Call.bsteps_isa, ``Sys.Call.tri_isa, ``Sys.Call.triCost_eq,
             ``Sys.Data.Triple.matchT, ``Sys.Data.mkRect_spec,
             ``Sys.Arena.alloc_arena, ``Sys.Arena.getLeft_spec, ``Sys.Arena.setVal_tree,
             ``Sys.Wp.sys_of_do, ``Sys.Wp.swap_isa, ``Sys.WpCtl.Triple.of_D,
             ``Sys.ByteMem.rdLE_wrLE, ``Sys.ByteMem.bulkCopy8_spec, ``Sys.Examples.bulkCopy_isa,
             ``Front.fin_lex_parse, ``Front.front_correct, ``Isa.exec_sound,
             ``SelfHost.Stage1.stage1_spec, ``Stage2.stage1_fixpoint,
             ``Stage2.pipeline_correct, ``Stage2.stage1_with_length,
             ``Stage2.pipeline_with_length, ``Stage2.image_rebuild, ``Stage2.two_generations,
             ``Stage2.text_fixed_point] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M1: {n}: {axs}"
