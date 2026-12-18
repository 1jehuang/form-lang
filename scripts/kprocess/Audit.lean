import Lean
import FormLang.Sys.KOwnedMap
import FormLang.Sys.KPartition
import FormLang.Backend.X64ServiceWire
import FormLang.Sys.KSerial
import FormLang.Sys.KJournal
import FormLang.Sys.KProcess
import FormLang.Sys.KPacket
import FormLang.Sys.KStore
import FormLang.Sys.KBootQuota

open FormLang.Sys FormLang.Backend.X64
open Lean in
run_meta do
  let targets := #[``KOwnedMap.contract, ``KOwnedMap.Prefix.ownership,
    ``KOwnedMap.doubleIssue, ``KOwnedMap.revoke, ``KOwnedMap.stale,
    ``KOwnedMap.otherProcess, ``KPartition.guarded, ``KPartition.wrong_tenant,
    ``KPartition.parallel, ``KPartition.separation, ``Receipt.decoded, ``Receipt.linked, ``Receipt.checked_pair,
    ``Receipt.checked_wire, ``Receipt.checked_interrupt, ``ServiceWire.resumed,
    ``ServiceWire.wire, ``KSerial.checked, ``KSerial.transmit, ``KSerial.ports,
    ``KSerial.Target.decoded, ``KSerial.Target.emitted,
    ``KJournal.compiled_prefix, ``KJournal.retry, ``KJournal.old_or_new,
    ``KJournal.committed, ``KJournal.completed, ``KJournal.kstore_recovery,
    ``KProcess.process_spec, ``KProcess.total, ``KProcess.contract, ``KProcess.published,
    ``KProcess.stale, ``KProcess.wait_once, ``KProcess.history, ``KProcess.reuse,
    ``KProcess.eligible_spec, ``KProcess.dispatch,
    ``KClone.clone_spec, ``KClone.total, ``KClone.contract, ``KClone.no_access,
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
