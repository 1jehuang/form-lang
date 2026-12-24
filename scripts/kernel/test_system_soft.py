"""One userspace restart of stock systemd, with the same running Form VM."""
import argparse
from pathlib import Path
import subprocess

from test_system_stop import check, command, entry, finish, native
from test_system_units import BANNER, ENV, HEADER, KERNEL, SERVICE

FIRST = 'form-soft.service'
LAST = 'form-resumed.service'
TARGET = 'default.target'
STATE = '/run/form-soft'
STATUS = 33
MARKERS = 'fresh serialized'

# Check LAST first. Its condition will be false until FIRST has written the
# state and requested that PID 1 serialize and re-execute the manager.
UNITS = {
    TARGET: HEADER + f'Requires={FIRST} {LAST}\nAfter={FIRST} {LAST}\n',
    FIRST: HEADER + f'ConditionPathExists=!{STATE}\nSuccessAction=soft-reboot-force\n' + SERVICE +
    command('ExecStart', f'[[ ! -e {STATE} ]]; echo pending >{STATE}; echo FORM:fresh'),
    LAST: HEADER + f'ConditionPathExists={STATE}\nBefore={FIRST}\n' + finish(STATUS) +
    command('ExecStart', f'read -r state <{STATE}; [[ $$state == pending ]]; echo FORM:serialized'),
}

# Neither a surviving /run nor two service messages alone establish a reboot.
# Match the manager's own debug messages, not strings printed by the services.
EVENTS = (b'FORM:fresh', b'Soft-rebooting.', b'Deserializing state...',
          b"Launching as effect of a 'soft-reboot' operation.", b'FORM:serialized', b'Shutting down.')


def guest():
    argv = entry(UNITS, TARGET)
    argv[-1] = (f'[[ ! -e {STATE} ]] || exit 71\n' + argv[-1] +
                ' --log-level=debug --log-color=no')
    return argv


def resumed(result):
    check(result, STATUS, MARKERS)
    events = tuple(line for line in result.stdout.splitlines() if line in EVENTS)
    if events != EVENTS:
        raise AssertionError(events)


def offline():
    native(UNITS, TARGET, FIRST, STATUS, MARKERS)
    end = f'Form Kernel: exit {STATUS:#x} '.encode()
    for sequence in (EVENTS, EVENTS[:1] + EVENTS[4:], EVENTS[:2] + EVENTS[3:],
                     EVENTS[:1] + EVENTS[1:4][::-1] + EVENTS[4:], EVENTS[:2] + EVENTS[1:]):
        result = subprocess.CompletedProcess([], STATUS, BANNER + b'\n'.join((*sequence, end, b'')), b'')
        try:
            resumed(result)
        except AssertionError:
            if sequence == EVENTS:
                raise
        else:
            if sequence != EVENTS:
                raise AssertionError(sequence)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('backend', choices=('native', 'kvm', 'tcg'))
    parser.add_argument('--initramfs', type=Path)
    args = parser.parse_args()
    if args.backend == 'native' and not args.initramfs:
        offline()
        print('offline: soft-reboot unit graph and replay controls passed')
    elif args.backend != 'native' and args.initramfs:
        cmd = [KERNEL, '--' + args.backend, '--root', '--report', '--memory', '2048',
               '--wall-ms', '60000', '--initramfs', args.initramfs, '--', *guest()]
        resumed(subprocess.run(cmd, env=ENV, input=b'', capture_output=True, timeout=90))
        print(f'{args.backend}: userspace soft reboot and manager exit passed')
    else:
        parser.error('--initramfs required for guest only')
