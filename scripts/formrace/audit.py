"""Form audit of the formrace kernel declarations (no Lean).

Each legacy Lean declaration audited by Audit.lean is mapped to its Form
port. Every mapping was statement-checked by hand against the Lean source
(conclusion and hypotheses agree up to the Form encoding of the same
definitions; notes record representation-only differences). The audit
checks each Form file with ./form --check and requires every mapped
declaration to be checked by term, using at most the axioms the legacy
audit allowed (propext, Quot.sound, Classical.choice).

OPEN lists the Lean declarations with no Form port yet, or whose Form
counterpart is strictly weaker. They are reported, not counted as audited.
Audit.lean stays only as the legacy record of those obligations
(scripts/formrace/Audit.lean, run by hand with `lake env lean`).
"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEGACY = ROOT / 'scripts' / 'formrace' / 'Audit.lean'

S, A = 'FormLang.Sys.', 'FormLang.Architecture.'
# Lean name -> (Form module, Form declaration, note)
PORTED = {
    S + 'KCarve.no_overflow': ('NatKCarve', 'no_overflow', 'conjunction packed as NoOv'),
    S + 'KCarve.carve_fit': ('NatKCarve', 'carve_fit', 'Separate unfolded to six disequalities; result packed as CarveOut'),
    S + 'KCarve.carve_miss': ('NatKCarve', 'carve_miss', ''),
    S + 'KCarve.carve_zero': ('NatKCarve', 'carve_zero', 'Separate unfolded'),
    S + 'KCarve.carve_isa': ('NatKCarve', 'carve_isa', 'if-then-else as IsaOut over leb'),
    S + 'KReady.covers': ('NatKReady', 'kr_covers', ''),
    S + 'KReady.schedule_spec': ('NatKReady', 'kr_schedule_spec', ''),
    S + 'KReady.selection': ('NatKReady', 'kr_selection', 'KReady.lean statement (not KReadyX64Low)'),
    S + 'KReady.no_ready': ('NatKReady', 'kr_no_ready', 'KReady.lean statement'),
    S + 'KReady.isolated': ('NatKReady', 'kr_isolated', ''),
    S + 'KReady.register_frame': ('NatKReady', 'kr_register_frame', ''),
    S + 'KGuest.interpret_span': ('KGuest', 'interpret_span', 'min-span agreement as SpanAgree'),
    S + 'KGuest.guest_correct': ('NatKGuest', 'kg_guest_correct', 'exists t c packed as KgGOk'),
    S + 'KGuest.guest_isa': ('NatKGuest', 'kg_guest_isa', 'packed as KgIOk'),
    S + 'KScrub.scrub_spec': ('NatKScrub', 'scrub_spec', 'Cleared and Preserved as KsOut'),
    S + 'KScrub.scrub_isa': ('NatKScrub', 'scrub_isa', ''),
    S + 'KScrub.result': ('NatKScrub', 'scrub_result', ''),
    S + 'KScrub.full_clear': ('NatKScrub', 'full_clear', ''),
    S + 'KScrub.isolation': ('NatKScrub', 'isolation', 'range test as OutR'),
    S + 'KScrub.reuse': ('NatKScrub', 'reuse', ''),
    S + 'KService.purge': ('KService', 'purge', 'Ext s: bank respects binary-numeral equality'),
    S + 'KService.noninterference': ('KService', 'noninterference', 'Ext hypotheses as in purge'),
    S + 'KService.budget': ('KService', 'budget', 'conjunction as Bud'),
    S + 'KService.trace_budget': ('KService', 'trace_budget', 'as BudT'),
    S + 'KService.stale': ('KService', 'stale', ''),
    S + 'KService.no_replay': ('KService', 'no_replay', ''),
    S + 'KInvoke.terminates': ('NatKInvoke', 'ki_terminates', 'exists packed as KiDone'),
    S + 'KInvoke.contract': ('NatKInvoke', 'ki_contract', 'packed as KiContract'),
    S + 'KInvoke.isolation': ('NatKInvoke', 'ki_isolation', 'packed as KiIso'),
    S + 'KTrace.Call.refines': ('NatKTrace', 'kt_call_ref', ''),
    S + 'KTrace.Trace.refines': ('NatKTrace', 'kt_trace_ref', ''),
    S + 'KTrace.Call.total': ('NatKTraceTotal', 'kt_call_total_t', 'RBytes q is Lean UInt8/List UInt8 typing'),
    S + 'KTrace.total': ('NatKTraceTotal', 'kt_total_t', 'RBAll qs is Lean Request typing'),
    S + 'KTrace.noninterference': ('NatKTrace', 'kt_noninterference', 'Ext hypotheses'),
    S + 'KAccess.guest_prefix': ('NatKAccess', 'guest_prefix', ''),
    S + 'KAccess.reset_prefix': ('NatKAccessReset', 'reset_prefix', 'both conjuncts as WrOK'),
    S + 'KAdmission.transition_spec': ('KAdmission', 'transition_spec', ''),
    S + 'KAdmission.Frame.other': ('KAdmissionSafe', 'ka_other', ''),
    'FormLang.Backend.X64.Dispatch.exactObject': ('X64DispatchObj', 'disp_exactObject', 'any symbol name'),
    'FormLang.Backend.X64.Dispatch.decoded': ('X64DispatchDecoded', 'disp_decoded', ''),
    'FormLang.Backend.X64.Dispatch.sysv': ('X64DispatchSysv', 'disp_sysv', 'Entry state as SRel source; final word eq as WM+SRel+footprint'),
    'FormLang.Backend.X64.Dispatch.Low.native_dominates': ('X64DispatchRSafe', 'native_dominates', 'both runs via wrapper_sysv (SvOut); Outside writes as equal bd_footprint; slow count = fast + 2'),
    'FormLang.Backend.X64.Dispatch.Low.execute': ('X64DispatchLowRun', 'execute', 'r15-relative addresses; footprint over dlView; frame via NEq'),
    'FormLang.Backend.X64.Dispatch.Low.competitor': ('X64DispatchPlans', 'competitor', ''),
    'FormLang.Backend.X64.Dispatch.Low.text_size': ('X64DispatchPlans', 'text_size', 'size via DPSize'),
    S + 'KImage.execution': ('NatKLoad', 'execution', 'At as recursive KAt'),
    S + 'KImage.history_iff': ('NatKImage', 'history_iff', ''),
    S + 'KImage.capstone': ('NatKImage', 'capstone', ''),
    S + 'KCarve.decoded': ('X64CarveDecoded', 'carve_decoded', 'text values = pin'),
    S + 'KCarve.exactObject': ('X64CarveObj', 'carve_exact', 'any symbol name; text values = pin'),
    S + 'KAdmission.layout': ('KAdmissionLayout', 'kaLayout', ''),
    S + 'KAdmission.Allowed.bounds': ('KAdmissionLayout', 'kaAllowed_bounds', ''),
    S + 'KAdmission.valid_empty': ('KAdmissionLayout', 'kaValid_empty', ''),
    S + 'KAdmission.machine_safe': ('KAdmissionSafe', 'kaMachine_safe', ''),
    S + 'KAdmission.reject': ('KAdmissionSafe', 'kaReject', ''),
    S + 'KAdmission.arena_bounds': ('KAdmissionSafe', 'kaArena_bounds', ''),
    S + 'KAdmission.transition_homed': ('KAdmissionSafe', 'kaTransition_homed', ''),
    S + 'KBootPages.checked': ('KBootPagesExact', 'checked', ''),
    S + 'KBootPages.confinement': ('KBootPagesExact', 'confinement', ''),
    S + 'KBootPages.no_cross': ('KBootPagesExact', 'no_cross', ''),
    S + 'KBootPages.linked_no_cross': ('KBootPagesExact', 'linked_no_cross', ''),
    A + 'Concurrent.link': ('ArchConcurrent', 'cc_link', 'Lean def of a Certified structure; Form theorem'),
    A + 'Concurrent.Observer.trace': ('ArchConcurrent', 'cc_observer_trace', ''),
    A + 'Concurrent.leadsTo_stutter': ('ArchConcurrent', 'leadsTo_stutter', ''),
    A + 'Counterexample.sound': ('ArchCounterexample', 'cx_sound', 'universally quantified depth'),
    A + 'Counterexample.complete': ('ArchCounterexample', 'cx_complete', ''),
    A + 'Counterexample.shortest': ('ArchCounterexample', 'cx_shortest', ''),
    A + 'Counterexample.LostUpdate.found_race': ('ArchCounterexample', 'cx_found_race', ''),
    A + 'Counterexample.LostUpdate.atomic_control': ('ArchCounterexample', 'cx_atomic_control', ''),
    A + 'BootDispatch.unique': ('ArchBootDispatch', 'bd_unique', ''),
    A + 'BootDispatch.dominates': ('ArchBootDispatch', 'bd_dominates', ''),
    A + 'BootDispatch.dispatch_exact': ('ArchBootDispatch', 'dispatch_exact', 'exists packed as DExact'),
    A + 'BootPair.compatible': ('ArchBootPair', 'bp_compatible', ''),
    A + 'BootPair.no_resurrection': ('ArchBootPair', 'bp_no_resurrection', 'step hypothesis as BpStepH'),
    A + 'BootPair.decision': ('ArchBootPair', 'bp_decision', 'packed as BpDec'),
    A + 'PairedImage.linked': ('ArchPairedGen', 'pg_linked_all', 'source bytes total in Form (no Except); generated ++ fixed membership as Or'),
    A + 'PairedImage.initialization': ('ArchPairedImage', 'pi_initialization', 'hypothesis pi_accept, implied by pg_accept'),
    A + 'PairedImage.confinement': ('KBootPagesExact', 'linked_no_cross', 'identical statement'),
}

# No Form port yet, or the Form counterpart is strictly weaker.
OPEN = {
    S + 'KMap.run': 'no Form port of KMap',
    S + 'KMap.run_isa': 'no Form port of KMap',
    S + 'KMap.Result.reject': 'no Form port of KMap (kom_reject is KOwnedMap)',
    S + 'KMap.Result.success': 'no Form port of KMap',
    S + 'KMap.Result.frame': 'no Form port of KMap',
    S + 'KMap.Result.other': 'no Form port of KMap',
    S + 'KMap.Result.outside': 'no Form port of KMap',
    S + 'KMap.Result.safe': 'no Form port of KMap',
    S + 'KMap.Result.after_fence': 'no Form port of KMap',
    **{S + 'KPipe.' + n: 'no Form port of KPipe' for n in (
        'send_code', 'receive_code', 'send_ok', 'receive_ok', 'send_full', 'receive_empty',
        'init', 'send_fifo', 'receive_fifo')},
    **{S + 'KWake.' + n: 'no Form port of KWake' for n in (
        'enqueue', 'full', 'block', 'dequeue', 'dispatch', 'invariant', 'no_lost_wakeup',
        'Sample.initial_safe')},
    A + 'BootPair.tenant': 'no Form port (Observer instance)',
    A + 'BootPair.initialized': 'no Form port',
    **{'FormLang.Backend.X64.Dispatch.' + n: 'no Form port of X64Dispatch(Low/Plans)' for n in (
        'Low.paired',)},
    S + 'KCarve.carve_srun': 'no Form port of KCarveX64',
    S + 'KCarve.carve_sysv': 'no Form port of KCarveX64',
    S + 'KImage.compile_handler': 'no Form port of Stage2 Pipeline',
}


# Same allowlist as the legacy Lean audit.
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def check(module):
    res = subprocess.run([str(ROOT / 'form'), '--check', str(ROOT / 'FormLang' / f'{module}.form')],
                         capture_output=True, text=True)
    if res.returncode != 0:
        sys.exit(f'{module}.form failed\n{(res.stdout + res.stderr)[-2000:]}')
    return module, res.stdout.splitlines()


def main() -> None:
    legacy = re.findall(r'^#print axioms (\S+)', LEGACY.read_text(), re.M)
    if not legacy or set(PORTED) & set(OPEN) or set(legacy) != set(PORTED) | set(OPEN):
        sys.exit('manifest does not partition the legacy audit list')
    modules = sorted({m for m, _, _ in PORTED.values()})
    with ThreadPoolExecutor(len(modules)) as pool:
        logs = dict(pool.map(check, modules))
    used = {}
    for lean, (module, decl, _) in PORTED.items():
        row = next((m for line in logs[module]
                    if (m := re.fullmatch(rf'checked {re.escape(decl)} by term(?: axioms: (.+))?', line))), None)
        if not row:
            sys.exit(f'{lean}: {module}.{decl} not checked by term')
        axioms = set(row[1].split(', ')) if row[1] else set()
        if axioms - ALLOWED:
            sys.exit(f'{lean}: {module}.{decl} uses unexpected axioms {sorted(axioms - ALLOWED)}')
        for ax in axioms:
            used.setdefault(ax, []).append(decl)
    print(f'{len(PORTED)} Form kernel declarations audited ({len(modules)} modules)')
    for ax, decls in sorted(used.items()):
        print(f'axiom {ax}: {", ".join(decls)}')
    print(f'OPEN: {len(OPEN)} legacy declarations without a full Form port')


if __name__ == '__main__':
    main()
