"""native: offline verification only. kvm/tcg --initramfs ARCH.cpio: stock PID 1."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from test_distro_boot import BANNER, ENV, KERNEL


FIRST = 'form-write.service'
LAST = 'form-read.service'
WRITE = 'FORM:producer:committed'
READ = 'FORM:consumer:verified'
# A distinctive container manager exit distinguishes success from a normal
# zero exit, even if both service messages reached the console.
STATUS = 23
REPORT = f'Form Kernel: exit {STATUS:#x} '.encode()
HEADER = '''[Unit]
DefaultDependencies=no
JobTimeoutSec=20s
FailureAction=exit-force
FailureActionExitStatus=71
'''
SERVICE = '''[Service]
Type=oneshot
TimeoutStartSec=8s
StandardOutput=tty
StandardError=inherit
TTYPath=/dev/console
'''
UNITS = {
    FIRST: HEADER + SERVICE + f'''RemainAfterExit=yes
ExecStart=/usr/bin/bash -ec '[[ $$PPID == 1 && ! -e /run/form-state ]]; echo committed >/run/form-state; echo {WRITE}'
''',
    LAST: HEADER + f'''Requires={FIRST}
After={FIRST}
SuccessAction=exit-force
SuccessActionExitStatus={STATUS}
''' + SERVICE + f'''ExecStart=/usr/bin/bash -ec '[[ $$PPID == 1 ]]; read -r value </run/form-state; [[ $$value == committed ]]; echo {READ}'
''',
}


def entry():
    # Guest text only. Keep units outside /run so early manager setup cannot
    # hide them. Do not pull in the distribution's default boot transaction.
    script = '''set -eu
[[ $$ == 1 ]]
export container=form PATH=/usr/bin LC_ALL=C
export SYSTEMD_UNIT_PATH=/etc/systemd/system
export SYSTEMD_GENERATOR_PATH= SYSTEMD_ENVIRONMENT_GENERATOR_PATH=
'''
    for name, body in UNITS.items():
        script += f"printf %s {shlex.quote(body)} >/etc/systemd/system/{name}\n"
    script += f'exec /usr/lib/systemd/systemd --system --unit={LAST} --log-target=console --show-status=no'
    return ['/usr/bin/bash', '--noprofile', '--norc', '-c', script]


def check(result):
    lines = result.stdout.replace(b'\r\n', b'\n').splitlines()
    evidence = [line for line in lines if line.startswith((b'FORM:', b'Form Kernel:'))]
    if (result.returncode != STATUS or result.stderr or
            evidence != [BANNER.rstrip(), WRITE.encode(), READ.encode(), REPORT] or
            lines[-1:] != [REPORT]):
        raise AssertionError(result)


def native():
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
               '--recursive-errors=yes', '/units/' + LAST]
        for name, body in UNITS.items():
            (root / name).write_text(body)
        for missing in (False, True):
            if missing:
                (root / FIRST).unlink()
            result = subprocess.run(cmd, input=b'', capture_output=True, env=ENV, timeout=10)
            if missing:
                if result.returncode != 1 or FIRST.encode() not in result.stderr:
                    raise AssertionError(result)
            elif result.returncode or result.stdout or result.stderr:
                raise AssertionError(result)

    a, b = WRITE.encode(), READ.encode()
    for markers, code, report, valid in [([a, b], STATUS, REPORT, True),
                                         ([b], STATUS, REPORT, False),
                                         ([b, a], STATUS, REPORT, False),
                                         ([a, a, b], STATUS, REPORT, False),
                                         ([a, b], 0, REPORT, False),
                                         ([a, b], STATUS, b'', False)]:
        output = BANNER + b'\n'.join([*markers, b'other log', report, b''])
        try:
            check(subprocess.CompletedProcess([], code, output, b''))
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
        native()
        print('offline: unit graph and rejection controls passed')
    elif args.backend != 'native' and args.initramfs:
        cmd = [KERNEL, '--' + args.backend, '--root', '--report', '--memory', '2048',
               '--wall-ms', '60000', '--initramfs', args.initramfs, '--', *entry()]
        check(subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=90))
        print(f'{args.backend}: ordered state transfer and manager exit passed')
    else:
        parser.error('--initramfs required for guest only')
