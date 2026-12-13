import Lean
import FormLang.Architecture.ServiceContinuity
import FormLang.Architecture.BootInputWitness

open FormLang FormLang.Architecture FormLang.Backend.X64 FormLang.Sys

open Lean in
run_meta do
  let roots := #[
    ``ServiceContinuity.construct, ``ServiceContinuity.result, ``ServiceContinuity.cleared,
    ``ServiceContinuity.after_reset, ``ServiceContinuity.peer_preserved,
    ``BootSecondEntry.afterA, ``BootSecondEntry.Ready.transport, ``BootSecondEntry.warm,
    ``Scrub.Low.resetMemory_high, ``Guest.ShimAccess.every_prefix,
    ``Guest.ShimAccess.header_byte, ``Guest.ShimAccess.push_byte,
    ``Guest.ShimAccess.every_call, ``Guest.ShimAccess.rejected,
    ``Dispatch.Access.prefix_safe, ``Dispatch.Access.every_attempt,
    ``Dispatch.Access.service_attempt, ``Dispatch.Access.Protected.no_user_walk,
    ``Dispatch.Access.execute, ``BootIRQAccess.Control.bounds,
    ``BootIRQAccess.Control.no_user_walk, ``BootIRQAccess.handler_access,
    ``BootIRQAccess.charge_bytes, ``BootIRQAccess.peer_preserved,
    ``BootIRQAccess.timer_effect, ``BootIRQAccess.dispatch_access, ``BootIRQAccess.timer_dispatch,
    ``ServiceRetirement.ExitAt.effect, ``ServiceRetirement.ExitAt.ret,
    ``ServiceRetirement.warm, ``ServiceRetirement.ordered_iff,
    ``BootExitContext.start, ``BootExitContext.complete, ``BootExitContext.delivered,
    ``BootSerialAccess.linked, ``BootSerialAccess.bounds, ``BootSerialAccess.disjoint,
    ``BootSerialAccess.byte_hit, ``BootSerialAccess.push, ``BootSerialAccess.Push.protect,
    ``BootSerialAccess.Push.older, ``BootSerialAccess.trace_push,
    ``BootSerialAccess.direct, ``BootSerialAccess.nested,
    ``Guest.RetAccess.every_return, ``Guest.RetAccess.Return.bytes,
    ``Guest.RetAccess.text_walk, ``Guest.RetAccess.certify,
    ``Guest.RetAccess.paired, ``Guest.RetAccess.Continuation.elf,
    ``ServiceExitGate.delivered, ``ServiceHandoff.reaches_exit, ``ServiceHandoff.sample_exit, ``ServiceHandoff.reports,
    ``ServiceHistory.accepts, ``ServiceHistory.accepted_finished, ``ServiceHistory.timer_refused,
    ``ServiceHistory.envelope,
    ``BootTraceSample.layout, ``BootTraceSample.agreement, ``BootTraceSample.sample_loads,
    ``BootTraceSample.operand_hits, ``BootTraceSample.exact_words,
    ``BootStackSafety.layout, ``BootStackSafety.Slot.byte, ``BootStackSafety.disjoint,
    ``BootStackSafety.linked_hits, ``BootStackSafety.no_user_walk, ``BootStackSafety.linked_entry,
    ``BootStackSafety.normalized, ``BootStackSafety.handler_reads, ``BootStackSafety.push_pop,
    ``BootStackSafety.restore_slots,
    ``BootPeerPause.admitted, ``BootPeerPause.interrupted, ``BootPeerPause.TimerEntry.ready,
    ``BootPeerPause.pause_trace, ``BootPeerPause.admitted_pause,
    ``BootReportHistory.stops_eq, ``BootReportHistory.finished_iff,
    ``BootReportHistory.Samples.reports_eq, ``BootReportHistory.Samples.host_iff,
    ``BootReportHistory.Samples.transcript_iff, ``BootReportHistory.Samples.rejection_iff,
    ``BootReportHistory.Samples.reverse_completion, ``BootReportHistory.Samples.timeout,
    ``Scrub.Low.Access.every_prefix, ``Scrub.Low.Access.every_attempt, ``Scrub.Low.Access.isolated,
    ``Quota.Access.prefix_safe, ``Quota.Access.every_attempt, ``Quota.Access.execute,
    ``Quota.Price.bound, ``Quota.Price.sequence, ``Quota.Price.compose, ``Quota.Price.paired,
    ``ServiceIsolation.same, ``ServiceIsolation.counted,
    ``ServiceIsolation.count_discloses, ``ServiceIsolation.specialized,
    ``ServiceCapstone.proof, ``ServiceCapstone.observer,
    ``ServiceCapstone.progress, ``ServiceCapstone.wrong_ticks,
    ``ServiceBounds.peer_rounds, ``ServiceBounds.load, ``ServiceBounds.dispatch_budget,
    ``ServiceBounds.conservation, ``ServiceBounds.paired_budget,
    ``ServicePolicy.quotas, ``ServicePolicy.admission_iff, ``ServicePolicy.peer_reply,
    ``ServiceCertificate.inputs, ``ServiceCertificate.exists_runs, ``ServiceCertificate.certificate,
    ``ServiceCertificate.release_iff, ``ServiceCertificate.reports_iff, ``ServiceCertificate.isolated,
    ``BootInputWitness.validate_iff, ``BootInputWitness.reject_gas,
    ``BootFaultPolicy.checked_host_iff, ``BootFaultPolicy.rejected_iff, ``BootFaultPolicy.fault_as_invalid,
    ``BootFaultPolicy.short_or_extra, ``BootFaultPolicy.reversed, ``BootFaultPolicy.malformed_exit,
    ``BootPauseChain.Chain.refines, ``BootPauseChain.prefix_completion, ``BootPauseChain.isolation,
    ``BootPauseChain.completed_burst, ``BootGuestReturn.instruction, ``BootResumeMemory.resume_chain,
    ``Guest.Access.no_store, ``Guest.Access.every_load, ``Guest.Access.resumed_load,
    ``Guest.Resume.Witness.lost_zero, ``Guest.Resume.Witness.lost_carry, ``Guest.Resume.Witness.lost_read,
    ``Quota.Low.execute, ``Quota.Low.decode, ``Quota.Low.reserve_dispatch, ``Quota.Low.placement,
    ``BootQuotaChain.possible, ``BootQuotaChain.safe, ``BootQuotaChain.noReplay,
    ``BootIRQBudget.Trace.conservation, ``BootIRQBudget.Trace.timer_retirement,
    ``BootIRQBudget.Trace.no_retry, ``BootIRQBudget.retirement,
    ``BootNativeExecution.History.exact_cost, ``BootNativeExecution.paired_lifecycle,
    ``Scrub.Low.both_cleared, ``Scrub.Low.erase_witness, ``Scrub.Low.quota_handoff,
    ``Guest.bitset_witness, ``Guest.Low.bitset_price, ``Guest.Low.bitset_attains,
    ``KBitset.Query.lower_bound, ``KBitset.guest_exact, ``KBitset.guest_optimal,
    ``BitsetPlan.improves, ``BitsetPlan.variable_cost, ``KScrub.Plans.reset_tradeoff,
    ``KScrub.Plans.beats_scrub, ``KScrub.Plans.equivalent]
  for name in roots do
    unless (← getEnv).find? name |>.any (fun d => d.isTheorem) do
      throwError m!"not a theorem: {name}"
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected dependency {ax} of {name}"
  logInfo m!"{roots.size} service proof roots passed the transitive axiom audit"
