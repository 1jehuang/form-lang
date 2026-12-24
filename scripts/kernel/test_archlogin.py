"""Stock PTY prompt: native or {kvm,tcg} --initramfs ARCH.cpio. Never submit a line."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from test_distro_boot import BANNER, ENV, KERNEL, base_tree

GETTY = '/usr/bin/agetty -i -J -N --nohostname --nohints -t 4 -'
SUPERVISE = r'''
set -eu
export PATH=/usr/bin SHELL=/usr/bin/bash LC_ALL=C TERM=vt100
coproc SESSION { exec /usr/bin/script -q -e -E never -c "exec $1" /dev/null; }
pid=$SESSION_PID
exec 3<&"${SESSION[0]}" 4>&"${SESSION[1]}"
read -r -t 8 -N 7 prompt <&3 || exit 11
printf 'prompt=%q\n' "$prompt"
[[ $prompt == 'login: ' ]] || exit 12
printf 'x\177' >&4
read -r -t 2 -N 4 reply <&3 || exit 13
printf 'reply=%q\n' "$reply"
[[ $reply == $'x\b \b' ]] || exit 14
rc=0
read -r -t 8 -N 1 extra <&3 || rc=$?
[[ $rc == 1 ]] || exit 15
exec 3<&- 4>&-
status=0
wait "$pid" || status=$?
printf 'status=%d\n' "$status"
[[ $status == 142 ]] || exit 16
'''


def entry(command):
    return ['/usr/bin/bash', '--noprofile', '--norc', '-c', SUPERVISE, 'supervise', command]


def native():
    if 0 in (os.getuid(), os.geteuid()):
        raise RuntimeError('run unprivileged')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        base_tree(root, ('bash', 'agetty', 'script'))
        (root / 'dev').mkdir()
        cmd = ['/usr/bin/bwrap', '--unshare-all', '--uid', '0', '--gid', '0',
               '--die-with-parent', '--new-session', '--ro-bind', root, '/',
               '--dev', '/dev', '--tmpfs', '/tmp', '--chdir', '/']
        check(cmd + entry(GETTY), 0, EXPECTED, 20)
        # Native rejection fixtures only. A matching banner without a live
        # line editor must fail even if the process exits successfully.
        for text, code, output in [('bogus: ', 12, b'prompt=bogus:\\ \n'),
                                   ('login: ', 13, b'prompt=login:\\ \n')]:
            command = f'''/usr/bin/bash -c 'printf "%s" "{text}"' '''
            check(cmd + entry(command), code, output, 20)


EXPECTED = b"prompt=login:\\ \nreply=$'x\\b \\b'\nstatus=142\n"


def check(cmd, code, output, timeout):
    result = subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=timeout)
    if result.returncode != code or result.stderr or result.stdout != output:
        raise AssertionError(result)


def guest(image, backend):
    cmd = [KERNEL, '--' + backend, '--root', '--report', '--memory', '2048',
           '--wall-ms', '60000', '--initramfs', image, '--', *entry(GETTY)]
    check(cmd, 0, BANNER + EXPECTED + b'\nForm Kernel: exit 0x0 \n', 90)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', choices=('native', 'kvm', 'tcg'))
    parser.add_argument('--initramfs', type=Path)
    args = parser.parse_args()
    if args.backend == 'native':
        if args.initramfs:
            parser.error('native never uses an image')
        native()
    elif args.initramfs:
        guest(args.initramfs, args.backend)
    else:
        parser.error('guest requires --initramfs')
    print(f'{args.backend}: agetty prompt, erase and SIGALRM teardown passed')
