import Lean
import FormLang.Architecture.ServiceKernelBoundary
import FormLang.Architecture.ServicePlatformConsole
import FormLang.Architecture.ServiceTickWitness
import FormLang.Backend.X64StagedRun
import FormLang.Architecture.ServiceLoader
import FormLang.Architecture.ServiceReuse
import FormLang.Architecture.ServicePreempt
import FormLang.Sys.KServiceSession
import FormLang.Sys.KServiceAdmission
import FormLang.Sys.KServicePrefix
import FormLang.Sys.KServiceMailbox
import FormLang.Architecture.ServicePilotReset
import FormLang.Architecture.ServicePilotReturn
import FormLang.Architecture.ServicePilotTerminal
import FormLang.Architecture.ServicePilotWipe
import FormLang.Architecture.ServicePilotConsole
import FormLang.Architecture.ServicePilotStart
import FormLang.Architecture.ServicePilotEnter
import FormLang.Architecture.ServicePilotDenied
import FormLang.Architecture.ServicePilotTlb
import FormLang.Architecture.ServicePilotTlbReuse
import FormLang.Architecture.ServicePilotTlbProject
import FormLang.Architecture.ServicePilotTableBridge
import FormLang.Architecture.ServicePilotTableRun
import FormLang.Architecture.ServicePilotReadyDerive
import FormLang.Architecture.ServicePilotIretLink
import FormLang.Architecture.ServicePilotPitDeadline
import FormLang.Architecture.ServicePilotRecordLink
import FormLang.Sys.KServiceMailboxCancel
import FormLang.Architecture.ServicePilotReadyClose
import FormLang.Architecture.ServicePilotAtomicCommit
import FormLang.Architecture.ServicePilotCommitBytes
import FormLang.Architecture.ServicePilotGprRestore
import FormLang.Architecture.ServicePilotRetCheck
import FormLang.Architecture.ServicePilotEnterDepth
import FormLang.Architecture.ServicePilotPopXlate
import FormLang.Architecture.ServicePilotXlateBridge
import FormLang.Architecture.ServicePilotStoreTargets
import FormLang.Architecture.ServicePilotXlateChain
import FormLang.Architecture.ServicePilotTenantB
import FormLang.Architecture.ServicePilotStubScan
import FormLang.Architecture.ServicePilotLoopTargets
import FormLang.Architecture.ServicePilotTrapLink
import FormLang.Architecture.ServicePilotAdKeep
import FormLang.Architecture.ServicePilotDeliveredAD
import FormLang.Architecture.ServicePilotTenantBPublish
import FormLang.Architecture.ServicePilotTimerDeliver
import FormLang.Architecture.ServicePilotPublishB
import FormLang.Architecture.ServicePilotAcceptStep
import FormLang.Architecture.ServicePilotSerial
import FormLang.Architecture.ServicePilotHandler
import FormLang.Architecture.ServicePilotIDT
import FormLang.Architecture.ServicePilotMode
import FormLang.Architecture.ServicePilotPorts
import FormLang.Architecture.ServicePilotCode
import FormLang.Sys.KServiceWordImage
import FormLang.Sys.KServiceDeviceImage
import FormLang.Sys.KServiceAckWire
import FormLang.Sys.KServiceWindow
import FormLang.Sys.KServiceStream
import FormLang.Sys.KServicePacketAccess
import FormLang.Architecture.ServicePilotFrame
import FormLang.Architecture.ServicePilotRestore
import FormLang.Architecture.ServiceTimerChain
import FormLang.Sys.KServiceFraming
import FormLang.Sys.KServiceMailboxProgress
import FormLang.Sys.KServiceMailboxPrivacy
import FormLang.Sys.KServiceMailboxBounds
import FormLang.Sys.KServiceSlotLayout
import FormLang.Sys.KServiceSlotPublish
import FormLang.Architecture.ServiceReuseChain
import FormLang.Architecture.ServiceLoaderTrace
import FormLang.Architecture.BootInputWitness

open FormLang FormLang.Architecture FormLang.Backend.X64 FormLang.Sys

open Lean in
run_meta do
  let roots := #[
    ``ServiceLane.rows_disjoint, ``ServiceKernel.implements, ``ServiceKernel.metered,
    ``ServiceKernel.covered, ``ServiceKernel.paired_source, ``ServiceKernel.linked,
    ``ServiceKernel.history, ``ServiceKernel.total, ``ServiceKernel.retire,
    ``ServiceKernel.lifecycle_refines, ``ServiceKernel.staged, ``ServiceKernel.admitted,
    ``ServiceKernel.no_replay, ``ServiceKernel.interrupt_start, ``ServiceKernel.interrupt_step,
    ``ServiceKernel.boot_schedule, ``ServiceKernel.reporting, ``ServiceKernel.observed,
    ``Hardware.ServiceDma.preserved, ``Hardware.ServiceDma.load_eq,
    ``Hardware.ServiceDma.run_agree, ``Hardware.ServiceDma.write_exclusion_insufficient,
    ``Hardware.ServiceIrq.ticks_mono, ``Hardware.ServiceIrq.progress,
    ``Hardware.ServiceIrq.count_bound, ``Hardware.ServiceIrq.bound,
    ``Hardware.ServiceIrq.starvation, ``Hardware.ServiceIrq.fair_witness,
    ``ServiceTickWindow.Accounting.ticks_le, ``ServiceTickWindow.Accounting.retirement,
    ``ServiceTickWindow.six_tick_retirement, ``ServiceTickWitness.six_tick_witness,
    ``ServiceModeSwitch.staged_bytes, ``ServiceModeSwitch.shipped_bytes,
    ``ServiceModeSwitch.execute, ``ServiceModeSwitch.witness, ``ServiceModeSwitch.concrete,
    ``ServiceLoader.block_eq, ``ServicePlatform.protected_private, ``ServicePlatform.dma_private,
    ``ServicePlatform.reload, ``ServicePlatform.tables, ``ServicePlatform.coupled,
    ``ServicePlatform.isolated, ``ServicePlatform.headers, ``ServicePlatform.target,
    ``ServicePlatform.enter, ``ServicePlatform.low_tables,
    ``ServiceSupervisor.walk_same, ``ServiceSupervisor.walk_ram,
    ``ServicePlatformAccess.same, ``ServicePlatformAccess.text, ``ServicePlatformAccess.history,
    ``ServicePlatformAccess.fetch,
    ``ServicePlatformBlocks.segment, ``ServicePlatformBlocks.transfer, ``ServicePlatformPages.transfer,
    ``ServicePlatformSnapshot.read, ``ServicePlatformSnapshot.loaded, ``ServicePlatformSnapshot.window,
    ``ServicePlatformSnapshot.admitted, ``ServicePlatformFetch.coverage,
    ``ServicePlatformLanding.landing, ``ServicePlatformLanding.call, ``ServicePlatformCall.issued,
    ``ServicePlatformGate.invoke, ``ServicePlatformGate.restore,
    ``ServicePlatformGate.resume, ``ServicePlatformGate.launch,
    ``BootPortSetup.exact_bytes, ``BootPortSetup.trace, ``ServiceLoaderTrace.recode,
    ``ServicePlatformSetup.setup, ``ServicePlatformSetup.entries,
    ``BootImageEntry.projected, ``Scrub.Low.range_at, ``Scrub.Low.Access.startup, ``Scrub.reset_decoded,
    ``ServicePlatformInitCode.check_iff, ``ServicePlatformInitCode.linked,
    ``ServicePlatformInitGuard.guards, ``ServicePlatformInitABI.Frame.trans,
    ``ServicePlatformInitWarm.ready, ``ServicePlatformInitEntry.gas, ``ServicePlatformInitEntry.handoff,
    ``ServicePlatformInitInput.fits, ``ServicePlatformInitInput.keep,
    ``ServicePlatformInitInput.gas, ``ServicePlatformInitInput.ret,
    ``ServicePlatformInitPrepare.prepare_state, ``ServicePlatformInitReturn.finish,
    ``ServicePlatformInitReset.prefix_safe, ``ServicePlatformInitReset.run,
    ``ServicePlatformInitDecision.enter, ``ServicePlatformInitDecision.leave,
    ``ServicePlatformInitLane.decision, ``ServicePlatformInitLane.Decision.prefix_safe,
    ``ServicePlatformInitLane.Decision.attempt, ``ServicePlatformInitLane.launch,
    ``ServicePlatformInitUnique.decision, ``ServicePlatformInitUnique.lane,
    ``ServicePlatformLaunch.targets, ``ServicePlatformLaunch.Body.start,
    ``ServicePlatformLaunch.run, ``ServicePlatformLaunch.continues,
    ``ServicePlatformLaunch.Run.reset_prefix, ``ServicePlatformLaunch.Run.unique,
    ``ServicePlatformLaunch.Run.fits, ``ServicePlatformLaunch.Run.held, ``ServicePlatformLaunch.uniform,
    ``ServicePlatformInitWarm.first, ``ServicePlatformInitBytes.word_eq, ``ServicePlatformInitBytes.loaded,
    ``ServicePlatformInitFetch.valid, ``ServicePlatformInitFetch.read,
    ``ServicePlatformInitReset.prefix_frame, ``ServicePlatformInitDecision.issue_frame,
    ``ServicePlatformLaunch.before_ret, ``ServicePlatformQuotaFrame.prefix_frame,
    ``ServicePlatformQuotaExtent.encoded, ``ServicePlatformQuotaExtent.extent,
    ``ServicePlatformInitWindows.window, ``ServicePlatformInitWindows.wrapper,
    ``ServicePlatformInitWindows.reset, ``ServicePlatformInitWindows.quota,
    ``ServicePlatformInitPC.successor, ``ServicePlatformInitDecode.instruction,
    ``ServicePlatformInitSlots.changed, ``ServicePlatformInitPrefix.coverage,
    ``ServicePlatformRun.Started.instructions,
    ``ServicePlatformStepWidth.width, ``ServicePlatformStepWidth.decode,
    ``ServicePlatformStepWindow.split, ``ServicePlatformStepWindow.decode,
    ``ServicePlatformStep.Steps.trans, ``ServicePlatformStep.Steps.one, ``ServicePlatformStep.Site.run,
    ``ServicePlatformStepCuts.stop, ``ServicePlatformStepCuts.every,
    ``ServicePlatformStepCuts.trace, ``ServicePlatformStepCuts.at_length,
    ``ServicePlatformWrapEnds.enter, ``ServicePlatformWrapEnds.leave,
    ``ServicePlatformWrapPrepare.gas, ``ServicePlatformWrapPrepare.run,
    ``ServicePlatformWrapArgs.reserve, ``ServicePlatformWrapArgs.dispatch,
    ``ServicePlatformWrapResult.reserve, ``ServicePlatformWrapResult.reserve_bad,
    ``ServicePlatformWrapResult.dispatch, ``ServicePlatformWrapResult.dispatch_bad,
    ``ServicePlatformStepBody.run, ``ServicePlatformStepLaunch.run,
    ``ServicePlatformStepStore.kept, ``ServicePlatformStepStore.seed, ``ServicePlatformStepStore.transfer,
    ``ServicePlatformStepRead.windowExact, ``ServicePlatformStepRead.window,
    ``ServicePlatformStepMarks.marks_nil, ``ServicePlatformStepMarks.marks_snoc,
    ``ServicePlatformStepMarks.repeated, ``ServicePlatformStepMarks.overlay,
    ``ServicePlatformStepWalk.one, ``ServicePlatformStepWalk.stop,
    ``ServicePlatformStepWalk.follow, ``ServicePlatformStepWalk.excess,
    ``ServicePlatformStepLaunch.connected, ``ServicePlatformStepLaunch.Connected.cut,
    ``ServicePlatformStepLaunch.Connected.walk, ``ServicePlatformStepLaunch.Connected.walk_iff,
    ``ServicePlatformStepLaunch.Connected.length_iff, ``ServicePlatformStepLaunch.Connected.finish,
    ``ServicePlatformRun.Started.connected, ``ServicePlatformRun.connected_witness,
    ``ServiceLoaderTrace.staged_from, ``ServiceLoaderTrace.Entries.quota, ``ServiceAccounts.close,
    ``ServicePlatformRun.started, ``ServicePlatformConsole.every,
    ``ServicePlatformCode.loaded, ``ServicePlatformCode.linked,
    ``ServicePlatformRun.request, ``ServicePlatformRun.three, ``ServicePlatformRun.timer,
    ``ServicePlatformRun.native, ``ServicePlatformRun.release, ``ServicePlatformRun.response,
    ``ServicePlatformRun.every, ``ServicePlatformRun.execute, ``ServicePlatformRun.witness,
    ``ServicePlatformUart.putc_exact, ``ServicePlatformUart.attempts_exist,
    ``ServicePlatformUart.attempts_exact, ``ServicePlatformUart.done_exact,
    ``ServicePortLog.read_cursor, ``ServicePlatformQueue.append, ``ServicePlatformQueue.shift,
    ``ServicePlatformQueue.exact_cursor, ``ServicePlatformQueue.same_ready,
    ``ServicePlatformQueue.complete, ``ServicePlatformQueue.prefix_refused,
    ``ServicePlatformConsole.lane_cursor, ``ServicePlatformConsole.rows_cursor,
    ``ServicePlatformConsole.correspondence, ``ServicePlatformConsole.release_iff,
    ``ServicePlatformConsole.console, ``ServicePlatformConsole.cursor_unique,
    ``ServicePlatformConsole.execute, ``ServicePlatformConsole.all_runs,
    ``ServicePilotSerial.error_first, ``ServicePilotSerial.timeout, ``ServicePilotSerial.budget,
    ``ServicePilotSerial.batch_bound, ``ServicePilotSerial.round_bound,
    ``ServicePilotSerial.window_bound, ``ServicePilotSerial.run_bound, ``ServicePilotSerial.combined,
    ``ServicePilotEnter.guards, ``ServicePilotEnter.selected, ``ServicePilotEnter.operands,
    ``ServicePilotEnter.iret, ``ServicePilotEnter.publish, ``ServicePilotEnter.restore, ``ServicePilotEnter.staged_restore,
    ``ServicePilotFrame.staged, ``ServicePilotFrame.controller,
    ``ServicePilotDenied.denied_step, ``ServicePilotDenied.delivered_writes,
    ``ServicePilotDenied.prior_unchanged, ``ServicePilotDenied.prefix_unchanged,
    ``ServicePilotDenied.fault_rows,
    ``ServicePilotTlb.switch_ready, ``ServicePilotTlb.no_stale_access,
    ``ServicePilotTlb.cached_entries, ``ServicePilotTlb.scrubbed_before_remap,
    ``ServicePilotTlbReuse.reused_load_word, ``ServicePilotTlbReuse.reused_load_byte,
    ``ServicePilotTlbReuse.next_load, ``ServicePilotTlbReuse.lands, ``ServicePilotTlbReuse.switch_frame,
    ``ServicePilotTlbProject.restaged_ready, ``ServicePilotTlbProject.restaged_projects,
    ``ServicePilotTlbProject.load_word, ``ServicePilotTlbProject.load_byte,
    ``ServicePilotTlbProject.initial_restaged_ready,
    ``ServicePilotTlbProject.store_lands, ``ServicePilotTlbProject.store_frame,
    ``ServicePilotTlbProject.switched_store, ``ServicePilotTlbProject.switched_store_keeps_outgoing,
    ``ServicePilotTableBridge.bridge_table, ``ServicePilotTableBridge.bridge_private,
    ``ServicePilotTableBridge.norm_ready, ``ServicePilotTableBridge.bridge_witness,
    ``ServicePilotTableBridge.reuse_byteTables, ``ServicePilotTableBridge.byteTables_image,
    ``ServicePilotTableBridge.load_word, ``ServicePilotTableBridge.load_byte,
    ``ServicePilotTableBridge.switched_store,
    ``ServicePilotTableRun.pair_tables, ``ServicePilotTableRun.loaded_tables,
    ``ServicePilotTableRun.chain_tables, ``ServicePilotTableRun.load_word,
    ``ServicePilotTableRun.load_byte,
    ``ServicePilotReadyDerive.entered_ready, ``ServicePilotReadyDerive.pilot_ready,
    ``ServicePilotReadyDerive.load_word, ``ServicePilotReadyDerive.load_byte,
    ``ServicePilotIretLink.path_raw, ``ServicePilotIretLink.path_entered,
    ``ServicePilotIretLink.path_ready, ``ServicePilotIretLink.pilot_path,
    ``ServicePilotIretLink.record_root,
    ``ServicePilotPitDeadline.pit_divisor, ``ServicePilotPitDeadline.programmed,
    ``ServicePilotPitDeadline.pic_irq0, ``ServicePilotPitDeadline.deadline,
    ``ServicePilotRecordLink.run_record, ``ServicePilotRecordLink.loaded_pilot_path,
    ``ServicePilotRecordLink.loaded_path_ready, ``ServicePilotRecordLink.only_a,
    ``Sys.KServiceMailboxCancel.abort_retry, ``Sys.KServiceMailboxCancel.ack_only_complete,
    ``Sys.KServiceMailboxCancel.charged_once, ``Sys.KServiceMailboxCancel.partial_no_ack,
    ``ServicePilotReadyClose.ready, ``ServicePilotReadyClose.ready_load_word,
    ``ServicePilotReadyClose.ready_load_byte, ``ServicePilotReadyClose.paired,
    ``ServicePilotAtomicCommit.gates, ``ServicePilotAtomicCommit.handler_masked,
    ``ServicePilotAtomicCommit.enter_masked, ``ServicePilotAtomicCommit.atomic,
    ``ServicePilotAtomicCommit.reachable,
    ``ServicePilotCommitBytes.endService_sweep, ``ServicePilotCommitBytes.controller_sweep,
    ``ServicePilotCommitBytes.call_sites, ``ServicePilotCommitBytes.commit_clean,
    ``ServicePilotCommitBytes.commit_atomic,
    ``ServicePilotGprRestore.ready, ``ServicePilotGprRestore.refines,
    ``ServicePilotGprRestore.ready_load_word, ``ServicePilotGprRestore.ready_load_byte,
    ``ServicePilotRetCheck.controller_stack, ``ServicePilotRetCheck.endService_stack,
    ``ServicePilotRetCheck.undecodedSite, ``ServicePilotRetCheck.ret_zero,
    ``ServicePilotEnterDepth.enter_stack, ``ServicePilotEnterDepth.reset_stack,
    ``ServicePilotEnterDepth.enter_store, ``ServicePilotEnterDepth.unique_writer,
    ``ServicePilotEnterDepth.linked, ``ServicePilotEnterDepth.saved_depth_discharged,
    ``ServicePilotEnterDepth.resetLens_verified,
    ``ServicePilotPopXlate.ident, ``ServicePilotPopXlate.slot_ident,
    ``ServicePilotPopXlate.restoreX_eq, ``ServicePilotPopXlate.ready,
    ``ServicePilotXlateBridge.walk_lo, ``ServicePilotXlateBridge.xlate_lo, ``ServicePilotXlateBridge.xlate_slot, ``ServicePilotXlateBridge.pops_live,
    ``ServicePilotXlateBridge.restoreL_eq, ``ServicePilotXlateBridge.restoreL_eq_X, ``ServicePilotXlateBridge.ready,
    ``ServicePilotStoreTargets.reset_any, ``ServicePilotStoreTargets.enter_operands, ``ServicePilotStoreTargets.enter_targets,
    ``ServicePilotStoreTargets.endService_targets, ``ServicePilotStoreTargets.endService_operands, ``ServicePilotStoreTargets.endService_reset,
    ``ServicePilotStoreTargets.ctrl_pinned, ``ServicePilotStoreTargets.ctrl_image, ``ServicePilotStoreTargets.mailbox_device, ``ServicePilotStoreTargets.ctrl_mailbox,
    ``ServicePilotStoreTargets.ctrl_staging, ``ServicePilotStoreTargets.controller_reset, ``ServicePilotStoreTargets.locals_apart,
    ``ServicePilotXlateChain.slot_eq, ``ServicePilotXlateChain.walkL_tables, ``ServicePilotXlateChain.slot_page, ``ServicePilotXlateChain.first, ``ServicePilotXlateChain.hit, ``ServicePilotXlateChain.seq_succ, ``ServicePilotXlateChain.xlate_seq, ``ServicePilotXlateChain.tables_seq, ``ServicePilotXlateChain.cr3_seq, ``ServicePilotXlateChain.seqTr_slot, ``ServicePilotXlateChain.restoreS_eq_X, ``ServicePilotXlateChain.ready,
    ``ServicePilotTenantB.pathT_a, ``ServicePilotTenantB.path_rawB, ``ServicePilotTenantB.path_readyB, ``ServicePilotTenantB.buildB_frame, ``ServicePilotTenantB.buildB_slots, ``ServicePilotTenantB.both_tables, ``ServicePilotTenantB.both_record, ``ServicePilotTenantB.both_slots_a, ``ServicePilotTenantB.both_slots_b, ``ServicePilotTenantB.slotB_lo, ``ServicePilotTenantB.restoreXB_eq, ``ServicePilotTenantB.restoreLB_eq, ``ServicePilotTenantB.poppedB, ``ServicePilotTenantB.ready_b, ``ServicePilotTenantB.ready_a, ``ServicePilotTenantB.ready_load_word_b, ``ServicePilotTenantB.ready_load_byte_b,
    ``ServicePilotStubScan.check_of_idt, ``ServicePilotStubScan.listing, ``ServicePilotStubScan.run_gate, ``ServicePilotStubScan.run_gate_check, ``ServicePilotStubScan.slots_agree, ``ServicePilotStubScan.delivered, ``ServicePilotStubScan.miss_saved,
    ``ServicePilotTenantBPublish.pathT_token, ``ServicePilotTenantBPublish.execute_iret, ``ServicePilotTenantBPublish.view_slot, ``ServicePilotTenantBPublish.selected, ``ServicePilotTenantBPublish.select_b, ``ServicePilotTenantBPublish.entry_record, ``ServicePilotTenantBPublish.entry_tables, ``ServicePilotTenantBPublish.entry_frame, ``ServicePilotTenantBPublish.agree_record, ``ServicePilotTenantBPublish.agree_tables, ``ServicePilotTenantBPublish.ready_entry,
    ``ServicePilotTimerDeliver.pic_base, ``ServicePilotTimerDeliver.pic_mask, ``ServicePilotTimerDeliver.pick_irq0, ``ServicePilotTimerDeliver.masked, ``ServicePilotTimerDeliver.ack_irq0, ``ServicePilotTimerDeliver.accept_irq0, ``ServicePilotTimerDeliver.timer,
    ``ServicePilotAcceptStep.take_eq_ack, ``ServicePilotAcceptStep.step_eq_accept, ``ServicePilotAcceptStep.masked_none, ``ServicePilotAcceptStep.shadow_none, ``ServicePilotAcceptStep.step_masked, ``ServicePilotAcceptStep.popf_if, ``ServicePilotAcceptStep.popf_iopl, ``ServicePilotAcceptStep.exec_inv, ``ServicePilotAcceptStep.guest_if_stable, ``ServicePilotAcceptStep.sti_cli_fault, ``ServicePilotAcceptStep.inv_0x202, ``ServicePilotAcceptStep.guest_then_accept,
    ``ServicePilotPublishB.decoded, ``ServicePilotPublishB.publish_bytes, ``ServicePilotPublishB.resume_offset, ``ServicePilotPublishB.same_publish, ``ServicePilotPublishB.reload_eq, ``ServicePilotPublishB.paired_excludes, ``ServicePilotPublishB.publish, ``ServicePilotPublishB.publish_path, ``ServicePilotPublishB.publish_pathB, ``ServicePilotPublishB.run_publish, ``ServicePilotPublishB.ready_published,
    ``ServicePilotLoopTargets.table_ok, ``ServicePilotLoopTargets.start_idt,
    ``ServicePilotLoopTargets.start_idt_gdt, ``ServicePilotLoopTargets.ctrl_head,
    ``ServicePilotLoopTargets.ctrl_head_gdt, ``ServicePilotGdtAll.all_scan,
    ``ServicePilotGdtAll.lgdt_only, ``ServicePilotGdtAll.ref_only,
    ``ServicePilotAdKeep.adKeep_false, ``ServicePilotEntryBWitness.src_not_ready,
    ``ServicePilotIretReady.ready_postIret_mem, ``ServicePilotKeptMasked.guest_run_masked,
    ``ServicePilotTrapLink.view_unview, ``ServicePilotTrapLink.derived_adR,
    ``ServicePilotTrapLink.entryB_load_run, ``ServicePilotTrapLink.walk_stack,
    ``ServicePilotTrapLink.call_store_xlate, ``ServicePilotTrapLink.call_load_xlate,
    ``ServicePilotTrapLink.call_readback, ``ServicePilotDeliveredAD.primeAD_off,
    ``ServicePilotDeliveredAD.delivered_primeADA, ``ServicePilotDeliveredAD.delivered_primeADB,
    ``ServicePilotDeliveredAD.delivered_fetchA, ``ServicePilotDeliveredAD.delivered_fetchB,
    ``ServicePilotDeliveredAD.witAD_deliveredA, ``ServicePilotDeliveredAD.witAD_deliveredB,
    ``ServicePilotStart.linked, ``ServicePilotStart.routing, ``ServicePilotStart.success,
    ``ServicePilotConsole.bounded, ``ServicePilotConsole.stalled,
    ``ServicePilotConsole.publicStatus, ``ServicePilotConsole.success_iff,
    ``ServicePilotWipe.encoded, ``ServicePilotWipe.registers,
    ``ServicePilotWipe.linked, ``ServicePilotWipe.exact, ``ServicePilotWipe.verified, ``ServicePilotWipe.refuse,
    ``ServicePilotTerminal.destination, ``ServicePilotTerminal.early_timer, ``ServicePilotTerminal.terminal,
    ``ServicePilotReturn.linked, ``ServicePilotReturn.mismatch, ``ServicePilotReturn.returns,
    ``ServicePilotReset.initial_sites, ``ServicePilotReset.initial_reset,
    ``ServicePilotReset.linked, ``ServicePilotReset.enter_stack, ``ServicePilotReset.execute,
    ``ServicePilotHandler.pushes, ``ServicePilotHandler.incoming, ``ServicePilotHandler.delivered,
    ``ServicePilotHandler.tick, ``ServicePilotHandler.mismatch, ``ServicePilotHandler.normal_exit,
    ``ServicePilotIDT.selected, ``ServicePilotIDT.deny_timer_int,
    ``ServicePilotIDT.normalized, ``ServicePilotIDT.handoff,
    ``ServicePilotPorts.exact_bytes, ``ServicePilotPorts.trace,
    ``ServicePilotMode.entry, ``ServicePilotMode.controls, ``ServicePilotMode.flags, ``ServicePilotMode.landing,
    ``ServicePilotRestore.installed, ``ServicePilotRestore.handoff,
    ``ServicePilotCode.linked, ``ServicePilotCode.user,
    ``KServiceWordImage.encode_length, ``KServiceWordImage.roundtrip,
    ``KServiceWordImage.canonical, ``KServiceWordImage.injective,
    ``KServiceDeviceImage.encode_length, ``KServiceDeviceImage.roundtrip,
    ``KServiceDeviceImage.canonical, ``KServiceDeviceImage.history,
    ``KServiceDeviceImage.fail_stop,
    ``KServiceAckWire.credit_invariant, ``KServiceAckWire.exact_reply,
    ``KServiceAckWire.reject_overflow, ``KServiceAckWire.serial_iff,
    ``KServiceAckWire.read_frame, ``KServiceAckWire.echo_exact,
    ``KServiceAckWire.stale_echo,
    ``KServiceStream.delivery,
    ``KServiceWindow.stopped, ``KServiceWindow.cutoff,
    ``KServiceWindow.Window.exhausted, ``KServiceWindow.fresh_ticket,
    ``KServiceWindow.binding, ``KServiceWindow.complete, ``KServiceWindow.Window.unique,
    ``KServiceWindow.Window.refines, ``KServiceWindow.Window.cut,
    ``KServiceWindow.cost, ``KServiceWindow.tight, ``KServiceWindow.pilot,
    ``KServicePacketAccess.Path.parsed_length, ``KServicePacketAccess.Path.header_bounds,
    ``KServicePacketAccess.Path.copy_exact, ``KServicePacketAccess.Path.writes_exact,
    ``KServicePacketAccess.Path.writes_bound, ``KServicePacketAccess.Path.reads_bound,
    ``KServicePacketAccess.Path.reads_exact, ``KServicePacketAccess.Path.zero_copy,
    ``KServicePacketAccess.Path.no_stage, ``KServicePacketAccess.Path.invalid_outer,
    ``KServicePacketAccess.Path.mismatch, ``KServicePacketAccess.Path.invalid_flag,
    ``KServicePacketAccess.Path.parsed_no_stage, ``KServicePacketAccess.Path.scans_bound,
    ``KServicePacketAccess.Path.clean_scan, ``KServicePacketAccess.decoded_length,
    ``KServicePacketAccess.decoded_path,
    ``ServicePilotFrame.slots, ``ServicePilotFrame.restore,
    ``ServicePilotFrame.Initial.project, ``ServicePilotFrame.Initial.trap,
    ``ServicePilotRestore.sites, ``ServicePilotRestore.returns,
    ``ServicePilotRestore.protected_region,
    ``ServiceTimerChain.wrapper, ``ServiceTimerChain.Chain.link,
    ``ServiceTimerChain.Chain.dispatch, ``ServiceTimerChain.Chain.timers,
    ``ServiceTimerChain.Chain.fits, ``ServiceTimerChain.startFits,
    ``ServiceTimerChain.Chain.spent, ``ServiceTimerChain.Chain.capacity,
    ``ServiceTimerChain.Chain.progress, ``ServiceTimerChain.Chain.bounded,
    ``ServiceTimerChain.Chain.exact_length, ``ServiceTimerChain.Loaded.credit,
    ``ServiceTimerChain.Chain.retireAt,
    ``KServiceFraming.roundtrip, ``KServiceFraming.consumed,
    ``KServiceFraming.oversized, ``KServiceFraming.terminal,
    ``KServiceFraming.incomplete,
    ``KServiceMailbox.pending_preserved, ``KServiceMailbox.commits_within_two,
    ``KServiceMailbox.committed_history, ``KServiceMailbox.committed_noninterference,
    ``KServiceMailbox.history_intake, ``KServiceMailbox.committed_counts,
    ``KServiceMailbox.history_bytes, ``KServiceMailbox.committed_bytes,
    ``KServiceSlotLayout.bounded, ``KServiceSlotLayout.encode_length,
    ``KServiceSlotLayout.zero_slack, ``KServiceSlotLayout.put_zero_slack,
    ``KServiceSlotLayout.roundtrip, ``KServiceSlotLayout.canonical,
    ``KServiceSlotLayout.injective,
    ``KServiceSlotPublish.read_image, ``KServiceSlotPublish.stable,
    ``KServiceSlotPublish.published_until, ``KServiceSlotPublish.release,
    ``ServiceReuseChain.frame, ``ServiceReuseChain.published,
    ``ServiceReuseChain.private_words, ``ServiceReuseChain.ready,
    ``ServiceReuseChain.second, ``ServiceReuseChain.extend,
    ``ServiceReuseChain.loaded,
    ``ServiceLoaderTrace.staged_result, ``ServiceLoaderTrace.staged_execute, ``ServiceLoaderTrace.staged_ready,
    ``KServiceMailbox.written, ``KServiceMailbox.peer, ``KServiceMailbox.source,
    ``KServiceMailbox.debit, ``KServiceMailbox.published, ``KServiceMailbox.retry,
    ``KServiceMailbox.held, ``KServiceMailbox.monotone, ``KServiceMailbox.stale,
    ``KServiceMailbox.history, ``KServiceMailbox.retained,
    ``ServiceLoader.byte, ``ServiceLoader.cold, ``ServiceLoader.tables,
    ``ServiceLoader.retained, ``ServiceLoader.restore, ``ServiceLoader.code,
    ``ServiceLoader.staged_restore, ``ServiceReuse.cleared_word, ``ServiceReuse.within_data,
    ``ServiceReuse.slots, ``ServiceReuse.frame, ``ServiceReuse.byte_frame,
    ``ServiceReuse.word, ``ServiceReuse.byte, ``ServiceReuse.no_stale,
    ``ServiceReuse.layout, ``ServiceReuse.payload, ``ServiceReuse.start,
    ``ServicePreempt.accounts, ``ServicePreempt.Timers.prefix_safe, ``ServicePreempt.Timers.progress,
    ``ServicePreempt.Timers.bounded, ``ServicePreempt.Stop.retire, ``KServiceSession.Frame.bounds,
    ``KServiceSession.Step.total, ``KServiceSession.Step.refines, ``KServiceSession.Step.malformed_unchanged,
    ``KServiceSession.Step.valid, ``KServiceSession.Step.rejected_unchanged, ``KServiceSession.Run.total,
    ``KServiceSession.Run.final_bank, ``KServiceSession.Run.encoded, ``KServiceSession.noninterference,
    ``KServiceSession.Run.split_append, ``KServiceSession.Run.stale_after, ``KServiceSession.Run.no_replay,
    ``KServiceAdmission.accounting, ``KServiceAdmission.stopped, ``KServiceAdmission.append,
    ``KServiceAdmission.owners, ``KServiceAdmission.receipts,
    ``KServicePump.blocked, ``KServicePump.correct, ``KServicePump.refines,
    ``KServicePump.poll_fits, ``KServicePump.drive_fits,
    ``KServiceArbiter.ready, ``KServiceArbiter.idle, ``KServiceArbiter.selected,
    ``KServiceArbiter.priority, ``KServiceArbiter.next, ``KServiceArbiter.delivers,
    ``KServiceArbiter.bounded,
    ``KServiceABI.fits, ``KServiceABI.roundtrip, ``KServiceABI.canonical,
    ``KServiceABI.exact_step, ``KServiceABI.idle, ``KServiceABI.overflow, ``KServiceABI.History.refines,
    ``KServiceLedger.bank_append, ``KServiceLedger.final_account, ``KServiceLedger.frame,
    ``KServiceLedger.prefix_conservation, ``KServiceLedger.rejected_unchanged, ``KServiceLedger.stale_after,
    ``KServiceLedger.no_replay, ``KServiceLedger.empty_free, ``KService.Wire.decode_encode,
    ``KService.Wire.decode_iff, ``KService.Wire.packet_bound, ``KService.Wire.no_trailing,
    ``ServiceInterrupts.routing, ``ServiceInterrupts.classified, ``ServiceInterrupts.tick, ``ServiceInterrupts.tick_returns,
    ``ServiceInterrupts.fault, ``ServiceInterrupts.fault_returns, ``ServiceInterrupts.malformed,
    ``ServiceInterrupts.reaches_reset, ``ServiceInterrupts.retire,
    ``ServiceInterrupts.rejected, ``ServiceInterrupts.failed,
    ``Backend.X64ShippedImage.shipped_setup, ``Backend.X64ShippedAccept.shipped_pages,
    ``Backend.X64ShippedAccept.staged_pages, ``Backend.X64ShippedPaired.shipped_paired,
    ``Backend.X64ShippedPaired.staged_paired, ``Backend.X64StagedRun.admission,
    ``Backend.X64StagedRun.frames, ``Backend.X64StagedRun.reset_link,
    ``Backend.X64StagedRun.supervisor, ``Backend.X64StagedRun.loaded, ``Backend.X64StagedRun.loaded_ready,
    ``ServiceSupervisor.certified, ``ServiceSupervisor.Block.warm,
    ``ServiceStart.first, ``ServiceResume.roundtrip, ``ServiceYieldRAM.preserved,
    ``ServicePeerRestore.retained, ``ServicePeerRestore.resume, ``ServiceLoaded.execute,
    ``ServiceRun.inheritRAM, ``ServiceRun.bounded, ``ServiceRun.outcome, ``ServiceGuards.linked,
    ``ServiceAccounts.checked, ``ServiceLifecycle.dirty, ``ServiceLifecycle.failed,
    ``ServiceLifecycle.unknown, ``ServiceLifecycle.run, ``ServicePortLog.paired, ``ServiceFinish.result,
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
