import FormLang.Backend.X64GuestResume
import FormLang.Backend.X64GuestCall
import FormLang.Backend.X64Bitset
import FormLang.Sys.KBuffer
import FormLang.Sys.KReservation
import Lean
import FormLang.Backend.X64PairedService

open FormLang.Backend.X64
open Lean in
run_meta do
  let targets := #[``Guest.Resume.simulation, ``Guest.Resume.every_return,
                   ``Guest.Resume.peer, ``Guest.Resume.Witness.lost_zero,
                   ``Guest.Resume.Witness.lost_carry, ``Guest.Resume.Witness.lost_read,
                   ``Guest.Shim.stage, ``Guest.Shim.invoke, ``Guest.Shim.targets,
                   ``Guest.Low.Wrapper.paired, ``Guest.Low.Wrapper.every_return,
                   ``Guest.Exit.decoded, ``Guest.Exit.output, ``Guest.Exit.peer_frame,
                   ``Guest.Call.complete, ``Guest.Call.warm_start,
                   ``FormLang.Sys.KReservation.safety, ``FormLang.Sys.KReservation.authorized,
                   ``FormLang.Sys.KReservation.restored_stale, ``Guest.Low.paired,
                   ``Guest.Low.every_return, ``Guest.Low.count_isolated, ``Guest.Low.count,
                   ``FormLang.Sys.KBuffer.prefix_safe, ``FormLang.Sys.KBuffer.contract,
                   ``FormLang.Sys.KBuffer.separation, ``FormLang.Sys.KBuffer.refund_disable,
                   ``FormLang.Sys.KBuffer.read_byte, ``FormLang.Sys.KBuffer.write_byte,
                   ``FormLang.Sys.KBitset.exact_count, ``FormLang.Sys.KBitset.returned,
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
