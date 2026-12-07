import Lean
import FormLang.Stage2.Bootstrap

-- Transitive declaration dependencies, not a text search for `sorry`.
open Lean in
run_meta do
  for n in #[``FormLang.SelfHost.Stage1.stage1_spec,
             ``FormLang.Stage2.stage1_fixpoint, ``FormLang.Stage2.pipeline_correct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
