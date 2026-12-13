import FormLang.Sys.KImage
import FormLang.Architecture.PairedImage
import FormLang.Architecture.Counterexample
import FormLang.Backend.X64DispatchPlans
import FormLang.Sys.KCarveX64
import FormLang.Sys.KRace
import FormLang.Sys.KAccess
import FormLang.Sys.KTrace
import FormLang.Sys.KAdmissionX64
import FormLang.Sys.KBootPages
import FormLang.Sys.KWake

#print axioms FormLang.Sys.KCarve.no_overflow
#print axioms FormLang.Sys.KCarve.carve_fit
#print axioms FormLang.Sys.KCarve.carve_miss
#print axioms FormLang.Sys.KCarve.carve_zero
#print axioms FormLang.Sys.KCarve.carve_isa
#print axioms FormLang.Sys.KMap.run
#print axioms FormLang.Sys.KMap.run_isa
#print axioms FormLang.Sys.KMap.Result.reject
#print axioms FormLang.Sys.KMap.Result.success
#print axioms FormLang.Sys.KMap.Result.frame
#print axioms FormLang.Sys.KMap.Result.other
#print axioms FormLang.Sys.KMap.Result.outside
#print axioms FormLang.Sys.KMap.Result.safe
#print axioms FormLang.Sys.KMap.Result.after_fence
#print axioms FormLang.Sys.KReady.covers
#print axioms FormLang.Sys.KReady.schedule_spec
#print axioms FormLang.Sys.KReady.selection
#print axioms FormLang.Sys.KReady.no_ready
#print axioms FormLang.Sys.KReady.isolated
#print axioms FormLang.Sys.KReady.register_frame
#print axioms FormLang.Sys.KPipe.send_code
#print axioms FormLang.Sys.KPipe.receive_code
#print axioms FormLang.Sys.KPipe.send_ok
#print axioms FormLang.Sys.KPipe.receive_ok
#print axioms FormLang.Sys.KPipe.send_full
#print axioms FormLang.Sys.KPipe.receive_empty
#print axioms FormLang.Sys.KPipe.init
#print axioms FormLang.Sys.KPipe.send_fifo
#print axioms FormLang.Sys.KPipe.receive_fifo
#print axioms FormLang.Sys.KGuest.interpret_span
#print axioms FormLang.Sys.KGuest.guest_correct
#print axioms FormLang.Sys.KGuest.guest_isa
#print axioms FormLang.Sys.KScrub.scrub_spec
#print axioms FormLang.Sys.KScrub.scrub_isa
#print axioms FormLang.Sys.KScrub.result
#print axioms FormLang.Sys.KScrub.full_clear
#print axioms FormLang.Sys.KScrub.isolation
#print axioms FormLang.Sys.KScrub.reuse
#print axioms FormLang.Sys.KService.purge
#print axioms FormLang.Sys.KService.noninterference
#print axioms FormLang.Sys.KService.budget
#print axioms FormLang.Sys.KService.trace_budget
#print axioms FormLang.Sys.KService.stale
#print axioms FormLang.Sys.KService.no_replay
#print axioms FormLang.Sys.KInvoke.terminates
#print axioms FormLang.Sys.KInvoke.contract
#print axioms FormLang.Sys.KInvoke.isolation
#print axioms FormLang.Sys.KTrace.Call.refines
#print axioms FormLang.Sys.KTrace.Call.total
#print axioms FormLang.Sys.KTrace.Trace.refines
#print axioms FormLang.Sys.KTrace.total
#print axioms FormLang.Sys.KTrace.noninterference
#print axioms FormLang.Sys.KAccess.guest_prefix
#print axioms FormLang.Sys.KAccess.reset_prefix
#print axioms FormLang.Sys.KAdmission.layout
#print axioms FormLang.Sys.KAdmission.Allowed.bounds
#print axioms FormLang.Sys.KAdmission.transition_spec
#print axioms FormLang.Sys.KAdmission.valid_empty
#print axioms FormLang.Sys.KAdmission.Frame.other
#print axioms FormLang.Sys.KAdmission.machine_safe
#print axioms FormLang.Sys.KAdmission.reject
#print axioms FormLang.Sys.KAdmission.arena_bounds
#print axioms FormLang.Sys.KAdmission.transition_homed
#print axioms FormLang.Sys.KBootPages.checked
#print axioms FormLang.Sys.KBootPages.confinement
#print axioms FormLang.Sys.KBootPages.no_cross
#print axioms FormLang.Sys.KBootPages.linked_no_cross
#print axioms FormLang.Sys.KWake.enqueue
#print axioms FormLang.Sys.KWake.full
#print axioms FormLang.Sys.KWake.block
#print axioms FormLang.Sys.KWake.dequeue
#print axioms FormLang.Sys.KWake.dispatch
#print axioms FormLang.Sys.KWake.invariant
#print axioms FormLang.Sys.KWake.no_lost_wakeup
#print axioms FormLang.Sys.KWake.Sample.initial_safe
#print axioms FormLang.Architecture.Concurrent.link
#print axioms FormLang.Architecture.Concurrent.Observer.trace
#print axioms FormLang.Architecture.Concurrent.leadsTo_stutter
#print axioms FormLang.Architecture.Counterexample.sound
#print axioms FormLang.Architecture.Counterexample.complete
#print axioms FormLang.Architecture.Counterexample.shortest
#print axioms FormLang.Architecture.Counterexample.LostUpdate.found_race
#print axioms FormLang.Architecture.Counterexample.LostUpdate.atomic_control
#print axioms FormLang.Architecture.BootDispatch.unique
#print axioms FormLang.Architecture.BootDispatch.dominates
#print axioms FormLang.Architecture.BootDispatch.dispatch_exact
#print axioms FormLang.Architecture.BootPair.compatible
#print axioms FormLang.Architecture.BootPair.tenant
#print axioms FormLang.Architecture.BootPair.no_resurrection
#print axioms FormLang.Architecture.BootPair.decision
#print axioms FormLang.Architecture.BootPair.initialized
#print axioms FormLang.Architecture.PairedImage.initialization
#print axioms FormLang.Architecture.PairedImage.linked
#print axioms FormLang.Architecture.PairedImage.confinement
#print axioms FormLang.Backend.X64.Dispatch.decoded
#print axioms FormLang.Backend.X64.Dispatch.exactObject
#print axioms FormLang.Backend.X64.Dispatch.sysv
#print axioms FormLang.Backend.X64.Dispatch.Low.competitor
#print axioms FormLang.Backend.X64.Dispatch.Low.text_size
#print axioms FormLang.Backend.X64.Dispatch.Low.native_dominates
#print axioms FormLang.Backend.X64.Dispatch.Low.execute
#print axioms FormLang.Backend.X64.Dispatch.Low.paired
#print axioms FormLang.Sys.KCarve.carve_srun
#print axioms FormLang.Sys.KCarve.carve_sysv
#print axioms FormLang.Sys.KCarve.decoded
#print axioms FormLang.Sys.KCarve.exactObject
#print axioms FormLang.Sys.KImage.execution
#print axioms FormLang.Sys.KImage.history_iff
#print axioms FormLang.Sys.KImage.capstone
#print axioms FormLang.Sys.KImage.compile_handler
