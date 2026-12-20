"""Form-side replacement for scripts/kprocess/Audit.lean (legacy Lean).

Audit.lean checked that each listed Lean theorem uses no axioms beyond
propext, Classical.choice and Quot.sound. Here each theorem maps to its Form
port. The audit checks every mapped Form file with ./form --check, requires
the exact report line for each declaration, and rejects any axiom outside
propext and Quot.sound (Form has no Classical.choice). It also rejects any
failed or unknown declaration.

The mapping uses each file's port header and the Lean name. Statement strength
follows the file headers (identical or stronger, with OPEN/NON-PORT noted there).
It was not re-derived here. OPEN rows are Lean obligations with no checked Form
counterpart yet. They are reported, not audited.
Usage: audit.py            run the audit
       audit.py --selftest reject synthetic bad reports
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
ALLOWED = {'propext', 'Quot.sound'}
PROVED = [
    ('KOwnedMap.contract', 'KOwnedMap.form', 'kom_contract'),
    ('KOwnedMap.Prefix.ownership', 'KOwnedMapSafe.form', 'kom_ownership'),
    ('KOwnedMap.doubleIssue', 'KOwnedMapSafe.form', 'kom_double_issue'),
    ('KOwnedMap.revoke', 'KOwnedMapSafe.form', 'kom_revoke'),
    ('KOwnedMap.stale', 'KOwnedMapSafe.form', 'kom_stale'),
    ('KOwnedMap.otherProcess', 'KOwnedMapSafe.form', 'kom_other_process'),
    ('KPartition.guarded', 'KPartition.form', 'kq_guarded'),
    ('KPartition.wrong_tenant', 'KPartition.form', 'kq_wrong_tenant'),
    ('KPartition.parallel', 'KPartition.form', 'kq_parallel'),
    ('KPartition.separation', 'KPartition.form', 'kq_separation'),
    ('ServiceWire.resumed', 'KServiceWireOracle.form', 'sw_resumed'),
    ('ServiceWire.wire', 'KServiceWireOracle.form', 'sw_wire'),
    ('KSerial.Target.decoded', 'KSerial.form', 'ks_decoded'),
    ('KSerial.Target.emitted', 'KSerial.form', 'ks_emitted'),
    ('KJournal.compiled_prefix', 'KJournal.form', 'kj_compiled_prefix'),
    ('KJournal.retry', 'KJournal.form', 'kj_retry'),
    ('KJournal.old_or_new', 'KJournal.form', 'kj_old_or_new'),
    ('KJournal.committed', 'KJournal.form', 'kj_committed'),
    ('KJournal.completed', 'KJournal.form', 'kj_completed'),
    ('KJournal.kstore_recovery', 'KJournal.form', 'kj_kstore_recovery'),
    ('KProcess.process_spec', 'KProcess.form', 'kp_process_spec'),
    ('KProcess.total', 'KProcess.form', 'kp_total'),
    ('KProcess.contract', 'KProcess.form', 'kp_contract'),
    ('KProcess.published', 'KProcess.form', 'kp_published'),
    ('KProcess.stale', 'KProcess.form', 'kp_stale'),
    ('KProcess.wait_once', 'KProcess.form', 'kp_wait_once'),
    ('KProcess.history', 'KProcessValid.form', 'kp_history'),
    ('KProcess.reuse', 'KProcessValid.form', 'kp_reuse'),
    ('KProcess.eligible_spec', 'KProcess.form', 'kp_eligible_spec'),
    ('KProcess.dispatch', 'KProcessDispatch.form', 'kp_dispatch'),
    ('KClone.clone_spec', 'KClone.form', 'kc_clone_spec'),
    ('KClone.total', 'KClone.form', 'kc_total'),
    ('KClone.contract', 'KClone.form', 'kc_contract'),
    ('KClone.no_access', 'KClone.form', 'kc_no_access'),
    ('KClone.parent', 'KClone.form', 'kc_parent'),
    ('KClone.addresses', 'KClone.form', 'kc_addresses'),
    ('KStore.terminates', 'KStore.form', 'ks_terminates'),
    ('KStore.contract', 'KStore.form', 'ks_contract'),
    ('KStore.reject', 'KStore.form', 'ks_reject'),
    ('KStore.frame', 'KStore.form', 'ks_frame'),
    ('KStore.write_isolation', 'KStore.form', 'ks_write_isolation'),
    ('KStore.read_isolation', 'KStore.form', 'ks_read_isolation'),
    ('KPacket.contract', 'KPacket.form', 'kp_contract'),
    ('KPacket.no_partial', 'KPacket.form', 'kp_no_partial'),
    ('KPacket.delivered', 'KPacket.form', 'kp_delivered'),
    ('KPacket.frame', 'KPacket.form', 'kp_frame'),
    ('KPacket.confinement', 'KPacket.form', 'kp_confinement'),
    ('KPacket.read_isolation', 'KPacket.form', 'kp_read_isolation'),
    ('KBootQuota.paired', 'KBootQuota.form', 'kbq_paired'),
    ('KBootQuota.ingress', 'KBootQuota.form', 'kbq_ingress'),
    ('KBootQuota.endService', 'KBootQuota.form', 'kbq_endService'),
    ('KBootQuota.retire', 'KBootQuota.form', 'kbq_retire'),
    ('KBootQuota.stale', 'KBootQuota.form', 'kbq_stale'),
    ('KClone.fork_agreement', 'KFork.form', 'fork_agreement'),
]
OPEN = [
    ('Receipt.decoded', 'X64ReceiptImage.form is uncommitted and does not check yet'),
    ('Receipt.linked', 'Form has per-span instances linked5..linked11 (X64ReceiptImage.form, uncommitted), not the generic span-membership statement'),
    ('Receipt.checked_pair', 'X64ReceiptImage.form is uncommitted and does not check yet'),
    ('Receipt.checked_wire', 'transmit/sent/wire_length PROVED in X64ReceiptWire.form; composition with checked_pair waits for X64ReceiptImage.form (uncommitted, does not check yet)'),
    ('Receipt.checked_interrupt', 'X64ReceiptImage.form is uncommitted and does not check yet'),
    ('KSerial.checked', 'no Form decl (KSerial.form header names ks_checked, which does not exist)'),
    ('KSerial.transmit', 'no Form decl (header names ks_transmit, which does not exist)'),
    ('KSerial.ports', 'no Form decl (header names ks_ports, which does not exist)'),
]


def audit(logs):
    """logs: file -> checker output. Returns a list of problems."""
    bad = []
    for f, log in logs.items():
        for line in log.splitlines():
            if re.search(r'\bfailed\b|unknown|error', line):
                bad.append(f'{f}: {line}')
            m = re.match(r'checked (\S+) by term axioms: (.*)$', line)
            if m:
                extra = set(a.strip() for a in m.group(2).split(',')) - ALLOWED
                if extra:
                    bad.append(f'{f}: {m.group(1)} uses {sorted(extra)}')
    for lean, f, d in PROVED:
        if not re.search(rf'^checked {re.escape(d)} by term( axioms: .*)?$', logs.get(f, ''), re.M):
            bad.append(f'{lean}: {f} did not check {d}')
    return bad


def selftest():
    f, d = PROVED[0][1], PROVED[0][2]
    good = {g: ''.join(f'checked {x} by term\n' for _, h, x in PROVED if h == g) for g in {r[1] for r in PROVED}}
    assert audit(good) == [], audit(good)
    for mut in (f'checked {d} by term axioms: sorryAx\n', f'declaration {d} failed type checking\n', ''):
        logs = dict(good)
        logs[f] = mut + good[f].replace(f'checked {d} by term\n', '')
        assert audit(logs), mut
    print('audit selftest: rejected unexpected axiom, failed and missing declaration')


def main():
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    logs = {}
    for f in sorted({r[1] for r in PROVED}):
        p = subprocess.run(['./form', '--check', f'FormLang/{f}'], cwd=ROOT, capture_output=True, text=True)
        logs[f] = p.stdout + p.stderr + ('' if p.returncode == 0 else f'\nerror: exit {p.returncode}')
    bad = audit(logs)
    for b in bad:
        print(b, file=sys.stderr)
    for lean, why in OPEN:
        print(f'OPEN {lean}: {why}')
    if bad:
        sys.exit(1)
    print(f'{len(PROVED)} process and lifecycle Form proof audits passed, {len(OPEN)} OPEN')


if __name__ == '__main__':
    main()
