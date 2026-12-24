"""native: offline only. kvm/tcg --initramfs ARCH.cpio: two stock PID 1 boots."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from test_system_units import BANNER, ENV, HEADER, KERNEL, SERVICE

BASE = 'form-base.service'
TOP = 'form-top.service'
READY = 'form-ready.service'
FINAL = 'form-final.service'
BAD = 'form-bad.service'
CHILD = 'form-child.service'
AUDIT = 'form-audit.service'


def command(kind, body):
    return f"{kind}=/usr/bin/bash -ec '[[ $$PPID == 1 ]]; {body}'\n"


def transition(kind, old, new):
    check = ('[[ ! -e /run/form-state ]]' if not old else
             f'read -r state </run/form-state; [[ $$state == {old} ]]')
    return command(kind, f'{check}; echo {new} >/run/form-state; echo FORM:{new}')


def finish(status):
    return f'SuccessAction=exit-force\nSuccessActionExitStatus={status}\n' + SERVICE


# Starting the target queues both stops. After= on TOP reverses during
# shutdown. FINAL must wait for both stop jobs, not just target activation.
STOP = {
    BASE: HEADER + SERVICE + 'RemainAfterExit=yes\n' +
    transition('ExecStart', None, 'base-up') + transition('ExecStop', 'top-down', 'base-down'),
    TOP: HEADER + f'Requires={BASE}\nAfter={BASE}\n' + SERVICE + 'RemainAfterExit=yes\n' +
    transition('ExecStart', 'base-up', 'top-up') + transition('ExecStop', 'ready', 'top-down'),
    READY: HEADER + f'Requires={TOP}\nAfter={TOP}\nOnSuccess=exit.target\n' + SERVICE +
    transition('ExecStart', 'top-up', 'ready'),
    'exit.target': HEADER + f'Conflicts={BASE} {TOP}\nRequires={FINAL}\nAfter={FINAL}\n',
    FINAL: HEADER + f'After={BASE} {TOP}\n' + finish(31) +
    command('ExecStart', 'read -r state </run/form-state; [[ $$state == base-down ]]; '
            '/usr/bin/rm /run/form-state; [[ ! -e /run/form-state ]]; echo FORM:clean'),
}

# Wants keeps the observer alive when the ordered Requires chain fails.
# Only the manager-provided stop environment can certify the expected exit.
FAIL = {
    BAD: '[Unit]\nDefaultDependencies=no\n' + SERVICE +
    command('ExecStart', 'echo FORM:attempt; exit 42') +
    command('ExecStopPost', '[[ $$SERVICE_RESULT == exit-code && $$EXIT_CODE == exited && '
            '$$EXIT_STATUS == 42 ]]; echo failed >/run/form-state; echo FORM:failed-42'),
    CHILD: HEADER + f'Requires={BAD}\nAfter={BAD}\n' + SERVICE +
    command('ExecStart', 'echo forbidden >/run/form-state; echo FORM:forbidden'),
    AUDIT: HEADER + f'Wants={CHILD}\nAfter={CHILD} {BAD}\n' + finish(32) +
    transition('ExecStart', 'failed', 'suppressed'),
}
CASES = [
    (STOP, READY, BASE, 31, 'base-up top-up ready top-down base-down clean'),
    (FAIL, AUDIT, BAD, 32, 'attempt failed-42 suppressed'),
]

def entry(units, start):
    # Guest text only. Keep units outside /run so early manager setup cannot
    # hide them. Do not pull in the distribution's default boot transaction.
    script = '''set -eu
[[ $$ == 1 ]]
export container=form PATH=/usr/bin LC_ALL=C
export SYSTEMD_UNIT_PATH=/etc/systemd/system
export SYSTEMD_GENERATOR_PATH= SYSTEMD_ENVIRONMENT_GENERATOR_PATH=
'''
    for name, body in units.items():
        script += f"printf %s {shlex.quote(body)} >/etc/systemd/system/{name}\n"
    script += f'exec /usr/lib/systemd/systemd --system --unit={start} --log-target=console --show-status=no'
    return ['/usr/bin/bash', '--noprofile', '--norc', '-c', script]


def check(result, status, markers):
    report = f'Form Kernel: exit {status:#x} '.encode()
    lines = result.stdout.replace(b'\r\n', b'\n').splitlines()
    evidence = [line for line in lines if line.startswith((b'FORM:', b'Form Kernel:'))]
    expected = [b'FORM:' + name.encode() for name in markers.split()]
    if (result.returncode != status or result.stderr or
            evidence != [BANNER.rstrip(), *expected, report] or lines[-1:] != [report]):
        raise AssertionError(result)


def native(units, start, required, status, markers):
    if 0 in (os.getuid(), os.geteuid()):
        raise RuntimeError('run unprivileged')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        cmd = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
               '--ro-bind', '/usr', '/usr', '--symlink', 'usr/lib', '/lib64',
               '--symlink', 'usr/lib', '/lib', '--ro-bind', root, '/units',
               '--setenv', 'SYSTEMD_ENVIRONMENT_GENERATOR_PATH', '/units/empty',
               '--tmpfs', '/run', '--tmpfs', '/tmp', '--setenv', 'SYSTEMD_UNIT_PATH', '/units',
               '/usr/bin/systemd-analyze', 'verify', '--man=no', '--generators=no',
               '--recursive-errors=yes', *('/units/' + name for name in units if name != required)]
        for name, body in units.items():
            (root / name).write_text(body)
        for missing in (False, True):
            if missing:
                (root / required).unlink()
            result = subprocess.run(cmd, input=b'', capture_output=True, env=ENV, timeout=10)
            if missing:
                if result.returncode != 1 or required.encode() not in result.stderr:
                    raise AssertionError(result)
            elif result.returncode or result.stdout or result.stderr:
                raise AssertionError(result)

    report = f'Form Kernel: exit {status:#x} '.encode()
    seq = [b'FORM:' + name.encode() for name in markers.split()]
    for events, code, valid in [(seq, status, True), (seq[:-1], status, False),
                                (seq[::-1], status, False), (seq * 2, status, False),
                                ([b'FORM:forbidden', *seq], status, False), (seq, 0, False)]:
        output = BANNER + b'\n'.join([*events, report, b''])
        try:
            check(subprocess.CompletedProcess([], code, output, b''), status, markers)
        except AssertionError:
            if valid:
                raise
        else:
            if not valid:
                raise AssertionError(output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', choices=('native', 'kvm', 'tcg'))
    parser.add_argument('--initramfs', type=Path)
    args = parser.parse_args()
    if args.backend == 'native' and not args.initramfs:
        for case in CASES:
            native(*case)
    elif args.backend != 'native' and args.initramfs:
        for units, start, _, status, markers in CASES:
            cmd = [KERNEL, '--' + args.backend, '--root', '--report', '--memory', '2048',
                   '--wall-ms', '60000', '--initramfs', args.initramfs, '--', *entry(units, start)]
            check(subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=90),
                  status, markers)
    else:
        parser.error('--initramfs required for guest only')
    print(f'{args.backend}: stop order and dependency failure checks passed')
