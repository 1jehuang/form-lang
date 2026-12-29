"""Diskless Multiboot TCG regression. Supply the authenticated ELF and pack.

One static userspace probe, one initrd, two emulated PCs. QMP checks the
paused machine that will actually boot. Userspace reports its own CPUID.
Requires QMP CPU qom-type and guest shutdown events, tested on QEMU 11.1.4.
This is not physical hardware coverage or a timing measurement.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
from typing import NamedTuple


class Platform(NamedTuple):
    machine: str
    bridge: int
    mib: int
    model: str
    disabled: str
    vendor: str
    signature: int


# Explicitly omit unsupported TCG features, not RDRAND. Fail on any further
# silent CPU feature fallback. CPUID.01H:EAX includes stepping and distinguishes
# display family/model 06h/3Ah (Intel) from 17h/01h (AMD).
PLATFORMS = (
    Platform('pc', 0x1237, 384, 'IvyBridge-v1', 'tsc-deadline', 'GenuineIntel', 0x306a9),
    Platform('q35', 0x29c0, 768, 'EPYC-v1',
             'fxsr-opt misalignsse osvw topoext nrip-save xsavec', 'AuthenticAMD', 0x800f12),
)

PROBE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s\n", __LINE__, #c); return 1; } } while (0)

int main(int argc, char **argv) {
    int native = argc == 2 && !strcmp(argv[1], "native");
    OK(native || argc == 1);
    // Exceed Form's 64 KiB pipe. The writer cannot finish without a reader.
    enum { SIZE = 65536 + 4099 };
    unsigned char *page = mmap(NULL, SIZE, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    OK(page != MAP_FAILED);
    for (unsigned i = 0; i < SIZE; ++i) page[i] = 1 + i % 251;
    int fd[2];
    OK(!pipe(fd));
    pid_t child = fork();
    OK(child >= 0);
    unsigned done = 0;
    if (!child) {
        OK(!close(fd[0]));
        for (unsigned i = 0; i < SIZE; ++i) page[i] ^= 0xa5;
        OK(!sched_yield());
        while (done < SIZE) {
            ssize_t n = write(fd[1], page + done, SIZE - done);
            OK(n > 0 && n <= SIZE - done);
            done += n;
        }
        OK(!close(fd[1]) && !munmap(page, SIZE));
        _exit(37);
    }
    OK(!close(fd[1]) && !sched_yield());
    uint32_t sum = 0;
    unsigned char buf[4093];
    for (;;) {
        ssize_t n = read(fd[0], buf, sizeof buf);
        OK(n >= 0 && (size_t)n <= sizeof buf && n <= SIZE - done);
        if (!n) break;
        for (ssize_t j = 0; j < n; ++j) {
            unsigned original = 1 + done % 251;
            OK(buf[j] == (original ^ 0xa5) && page[done] == original);
            ++done;
            sum += done * buf[j];
        }
    }
    OK(done == SIZE && !close(fd[0]) && !munmap(page, SIZE));
    int status;
    OK(waitpid(child, &status, 0) == child && WIFEXITED(status) && WEXITSTATUS(status) == 37);
    char identity[64] = "";
    if (!native) {
        unsigned a, b, c, d;
        char vendor[13] = "";
        OK(__get_cpuid(0, &a, &b, &c, &d));
        memcpy(vendor, &b, 4);
        memcpy(vendor + 4, &d, 4);
        memcpy(vendor + 8, &c, 4);
        OK(__get_cpuid(1, &a, &b, &c, &d));
        snprintf(identity, sizeof identity, "%s/%08x rdrand=%u ", vendor, a, (c >> 30) & 1);
    }
    char line[160];
    int n = snprintf(line, sizeof line, "%sbytes=%u sum=%08x child=%d\n",
                     identity, done, sum, WEXITSTATUS(status));
    OK(n > 0 && (size_t)n < sizeof line && write(1, line, n) == n);
    return 0;
}
'''


def native(root, env):
    probe = root / 'probe'
    subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-Werror',
                    '-x', 'c', '-', '-o', probe], input=PROBE.encode(), cwd=root,
                   check=True, timeout=30, env=env)
    run = subprocess.run([probe, 'native'], stdin=subprocess.DEVNULL, capture_output=True,
                         cwd=root, env=env, timeout=10)
    # Independent weighted sum of the expected transformed bytes, modulo 2^32.
    total = sum((i + 1) * ((1 + i % 251) ^ 0xa5) for i in range(69635)) & 0xffffffff
    line = f'bytes=69635 sum={total:08x} child=37\n'.encode()
    if run.returncode or run.stdout != line or run.stderr:
        raise AssertionError((run.returncode, run.stdout, run.stderr))
    return probe, run.stdout


COMMANDS = ('qmp_capabilities', 'query-status', 'query-pci', 'query-cpus-fast',
            'query-memory-size-summary', 'query-block', 'cont')


def check_qmp(p, wire):
    greeting, *messages = map(json.loads, wire.splitlines())
    replies = [msg for msg in messages if 'event' not in msg]
    if (set(greeting) != {'QMP'} or tuple(msg.get('id') for msg in replies) != COMMANDS
            or any(set(msg) != {'id', 'return'} for msg in replies)):
        raise ValueError('invalid QMP exchange')
    # Event timestamps vary. Only accept a resume followed by guest shutdown.
    events = [msg for msg in messages if 'event' in msg]
    if ([msg['event'] for msg in events] != ['RESUME', 'SHUTDOWN']
            or events[-1]['data'] != {'guest': True, 'reason': 'guest-shutdown'}):
        raise ValueError(events)
    info = {msg['id']: msg['return'] for msg in replies}
    if (info['qmp_capabilities'] != {} or info['cont'] != {} or info['query-block'] != []
            or info['query-status']['status'] != 'prelaunch'
            or info['query-status']['running'] is not False):
        raise ValueError('expected a paused diskless guest')
    memory = info['query-memory-size-summary']
    if memory['base-memory'] != p.mib << 20 or memory.get('plugged-memory', 0):
        raise ValueError(memory)
    cpu, = info['query-cpus-fast']
    if (cpu['cpu-index'] != 0 or cpu['target'] != 'x86_64'
            or cpu['qom-type'] != p.model + '-x86_64-cpu'):
        raise ValueError(cpu)
    bus, = info['query-pci']
    if any(dev['class_info']['class'] >> 8 == 0x02 for dev in bus['devices']):
        raise ValueError('unexpected PCI network device')
    bridges = [(dev['id']['vendor'], dev['id']['device']) for dev in bus['devices']
               if dev['slot'] == dev['function'] == 0 and dev['class_info']['class'] == 0x0600]
    if bus['bus'] or bridges != [(0x8086, p.bridge)]:
        raise ValueError(bridges)


def receipt(line):
    # Entry.form: putByte emits one diagnostic frame per byte. The probe
    # writes one stdout frame. Reject extra bytes on *any* channel.
    def diagnostic(data):
        return b''.join(struct.pack('<BHB', 3, 1, ch) for ch in data)
    return (diagnostic(b'Form Kernel: x86_64\n') + struct.pack('<BH', 1, len(line)) + line
            + diagnostic(b'\nForm Kernel: exit 0x0 \n') + struct.pack('<BHB', 4, 1, 0))


def check_result(p, run, wire, expected):
    line = f'{p.vendor}/{p.signature:08x} rdrand=1 '.encode() + expected
    # Guest status zero means debug-exit word 1 and QEMU status (1 << 1) | 1.
    if run.returncode != 3 or run.stderr or wire != receipt(line):
        summary = wire.replace(b'\x03\x01\x00', b'')  # Strip headers for display only.
        raise AssertionError((p.machine, run.returncode, run.stderr[:256], summary[:256]))
    check_qmp(p, run.stdout)
    return line.decode().strip()


def boot(p, kernel, initrd, expected, env):
    root = initrd.parent
    debug = root / (p.machine + '.debug')
    cpu = p.model + ',rdrand=on,enforce=on' + ''.join(f',{f}=off' for f in p.disabled.split())
    cmd = ['qemu-system-x86_64', '-no-user-config', '-nodefaults', '-machine', p.machine,
           '-accel', 'tcg', '-cpu', cpu, '-smp', '1', '-m', str(p.mib), '-display', 'none',
           '-net', 'none', '-no-reboot', '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
           '-debugcon', 'file:' + debug.name, '-S', '-qmp', 'stdio',
           '-kernel', kernel, '-initrd', initrd]
    requests = ''.join(json.dumps({'execute': name, 'id': name}) + '\n' for name in COMMANDS)
    run = subprocess.run(cmd, input=requests.encode(), capture_output=True, cwd=root,
                         env=env, timeout=90)
    wire = debug.read_bytes() if debug.exists() else b''
    result = check_result(p, run, wire, expected)
    print(f'{p.machine} 8086:{p.bridge:04x} {p.mib}MiB {p.model} {result}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--selftest', action='store_true')
    mode.add_argument('--kernel', type=Path)
    parser.add_argument('--pack', type=Path)
    args = parser.parse_args()
    if args.selftest and args.pack:
        parser.error('--selftest takes no pack')
    if args.kernel and not (args.kernel.is_absolute() and args.pack and args.pack.is_absolute()):
        parser.error('supply --kernel ABS --pack ABS')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        probe, expected = native(root, env)
        if args.selftest:
            print('native', expected.decode().strip())
            return
        initrd = root / 'boot'
        with initrd.open('xb') as output:
            # ticks, trace off, argc, envc, argv[0], then guest/host file pair
            subprocess.run([args.pack, '6000', '0', '1', '0', '/probe', '/probe', probe],
                           stdin=subprocess.DEVNULL, stdout=output, cwd=root, env={},
                           check=True, timeout=30)
        with args.kernel.open('rb') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for platform in PLATFORMS:
                boot(platform, args.kernel, initrd, expected, env)


if __name__ == '__main__':
    main()
