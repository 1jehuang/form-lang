"""native: offline verification only. kvm/tcg --initramfs ARCH.cpio: stock PID 1."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from test_distro_boot import BANNER, ENV, KERNEL
from test_archlogin import EXPECTED, GETTY, SUPERVISE
from test_system_units import HEADER, SERVICE

FIRST = 'form-login.service'
LAST = 'form-clean.service'
START = 'FORM:login:started'
DONE = 'FORM:login:reaped'
STATUS = 29
REPORT = f'Form Kernel: exit {STATUS:#x} '.encode()
PROBE = f"[[ $PPID == 1 ]] || exit 17\necho {START}\n" + SUPERVISE + '\nexit 37\n'
UNITS = {
    FIRST: HEADER + SERVICE.replace('8s', '19s') + f'''RemainAfterExit=yes
SuccessExitStatus=37
ExecStart=/usr/bin/bash --noprofile --norc /etc/systemd/system/form-probe '{GETTY}'
''',
    LAST: HEADER + f'''Requires={FIRST}
After={FIRST}
SuccessAction=exit-force
SuccessActionExitStatus={STATUS}
''' + SERVICE + f'''ExecStart=/usr/bin/bash -ec '[[ $$PPID == 1 ]]; echo {DONE}'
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
    for name, body in {**UNITS, "form-probe": PROBE}.items():
        script += f"printf %s {shlex.quote(body)} >/etc/systemd/system/{name}\n"
    script += f'exec /usr/lib/systemd/systemd --system --unit={LAST} --log-target=console --log-level=err --show-status=no'
    return ['/usr/bin/bash', '--noprofile', '--norc', '-c', script]


def check(result):
    lines = result.stdout.replace(b'\r\n', b'\n').splitlines()
    expected = [START.encode(), *EXPECTED.splitlines(), DONE.encode()]
    evidence = [line for line in lines if line.startswith(
        (b'FORM:', b'Form Kernel:', b'prompt=', b'reply=', b'status='))]
    if (result.returncode != STATUS or result.stderr or
            evidence != [BANNER.rstrip(), *expected, REPORT] or lines[-1:] != [REPORT]):
        raise AssertionError(result)
    start = lines.index(START.encode())
    if lines[start:start + len(expected)] != expected:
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

    prompt, reply, status = EXPECTED.splitlines()
    good = [START.encode(), prompt, reply, status, DONE.encode()]
    for markers, code, report, valid in [
            (good, STATUS, REPORT, True),
            (good[1:], STATUS, REPORT, False),
            (good[:-1], STATUS, REPORT, False),
            ([good[0], b'prompt=bogus', *good[2:]], STATUS, REPORT, False),
            ([*good[:2], b'reply=x', *good[3:]], STATUS, REPORT, False),
            ([*good[:3], b'status=0', good[-1]], STATUS, REPORT, False),
            ([*good[:2], prompt, *good[2:]], STATUS, REPORT, False),
            (good, 0, REPORT, False),
            (good, STATUS, b'Form Kernel: exit 0x0 ', False)]:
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
        print('offline: login unit graph and rejection controls passed')
    elif args.backend != 'native' and args.initramfs:
        cmd = [KERNEL, '--' + args.backend, '--root', '--report', '--memory', '2048',
               '--wall-ms', '60000', '--initramfs', args.initramfs, '--', *entry()]
        check(subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=90))
        print(f'{args.backend}: PTY prompt, erase, timeout and manager exit passed')
    else:
        parser.error('--initramfs required for guest only')
