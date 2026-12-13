import Lean
import FormLang.Architecture.ServiceIsolation
import FormLang.Architecture.BootInputWitness

open FormLang FormLang.Architecture FormLang.Backend.X64 FormLang.Sys

open Lean in
run_meta do
  let roots := #[``ServiceIsolation.same, ``ServiceIsolation.counted,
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
