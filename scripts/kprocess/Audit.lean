import Lean
import FormLang.Sys.KClone
import FormLang.Sys.KPacket
import FormLang.Sys.KStore
import FormLang.Sys.KBootQuota

open FormLang.Sys
open Lean in
run_meta do
  let targets := #[``KClone.total, ``KClone.contract, ``KClone.no_access,
    ``KClone.parent, ``KClone.addresses, ``KClone.fork_agreement,
    ``KStore.terminates, ``KStore.contract, ``KStore.reject, ``KStore.frame,
    ``KStore.write_isolation, ``KStore.read_isolation,
    ``KPacket.contract, ``KPacket.no_partial, ``KPacket.delivered,
    ``KPacket.frame, ``KPacket.confinement, ``KPacket.read_isolation,
    ``KBootQuota.paired, ``KBootQuota.ingress, ``KBootQuota.endService, ``KBootQuota.retire, ``KBootQuota.stale]
  for n in targets do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected axiom in {n}: {ax}"
  logInfo m!"{targets.size} process and lifecycle proof audits passed"
