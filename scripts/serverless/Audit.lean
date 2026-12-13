import FormLang.Sys.KBitset
import Lean
import FormLang.Backend.X64PairedService

open FormLang.Backend.X64
open Lean in
run_meta do
  let targets := #[``FormLang.Sys.KBitset.exact_count, ``FormLang.Sys.KBitset.returned,
                   ``Service.execute, ``Service.every_return, ``Service.Finished.safe,
                   ``Service.finish, ``Service.noninterference, ``Placement.raw_fails,
                   ``Placement.separated, ``PairedService.start_ok, ``PairedService.linked,
                   ``PairedService.predicted_return, ``PairedService.execute, ``PairedService.same_receipt,
                   ``Scrub.reset_decoded, ``Scrub.linked_decode]
  for target in targets do
    for ax in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"{target} depends on {ax}"
  logInfo m!"{targets.size} linked service proof audits passed"
