"""Real KVM check that a running paired supervisor cannot leave its syscall list.

Run: /usr/bin/python3 -IBS test_bank_filter.py PATH/TO/form-kernel
Each case lets both banks run, then rewrites one of the supervisor's own calls
at its entry stop. Linux applies seccomp after that stop, so this is what a
hijacked supervisor would meet. It must die from SIGSYS and the launch must
report 126. An unchanged run must still end normally. This tests the installed
filter on this kernel. It does not cover calls Linux exempts from seccomp.
"""
import ctypes
import os
from pathlib import Path
import signal
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair
from test_bank_io import TIMEOUT, check, python_image

libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.argtypes = [ctypes.c_long] * 4
libc.ptrace.restype = ctypes.c_long
CONT, GETREGS, SETREGS, POKE, SYSCALL, SEIZE, INTERRUPT = 7, 12, 13, 4, 24, 0x4206, 0x4207
R10, R8, RAX, RDX, RSI, RDI, NR, RIP = 7, 9, 10, 12, 13, 14, 15, 16
KVM_RUN = 0xae80
WALL = 0x40000000

# Number, then up to four arguments.
CALLS = {
    'getpid': (39,), 'mmap': (9, 0, 4096, 3, 0x22), 'mprotect': (10, 0, 4096, 5),
    'socket': (41, 1, 1, 0), 'sendto': (44, 1, 0, 0, 0), 'clone': (56, 17),
    'execve': (59, 0, 0, 0), 'kill': (62, 0, 0), 'unlink': (87, 0), 'open': (2, 0, 0, 0),
    'ptrace': (101, 0), 'prctl': (157, 38, 1, 0, 0), 'process_vm_readv': (310, 1),
    'seccomp': (317, 1, 0, 0), 'io_uring_setup': (425, 1, 0), 'x32 read': (WALL, 0, 0, 0),
    'ioctl KVM_CREATE_VM': (16, 0, 0xae01, 0), 'ioctl TIOCSTI': (16, 0, 0x5412, 0),
    'openat for reading': (257, -100, 0, 0, 0), 'openat without O_EXCL': (257, -100, 0, 0xa0042, 0o600),
}


def ptrace(request, pid, addr=0, data=0):
    ctypes.set_errno(0)
    got = libc.ptrace(request, pid, addr, data)
    if got < 0:
        raise OSError(ctypes.get_errno(), f'ptrace {request:#x}')


def supervisor(parent):
    end = time.monotonic() + TIMEOUT
    while time.monotonic() < end:
        kids = Path(f'/proc/{parent}/task/{parent}/children').read_text().split()
        if kids:
            return int(kids[0])
    raise AssertionError('no supervisor')


def drive(kid, call):
    # Return the terminating signal, or 0 for a plain exit.
    regs = (ctypes.c_ulonglong * 27)()
    at = ctypes.addressof(regs)
    ptrace(SEIZE, kid, 0, 1)
    ptrace(INTERRUPT, kid)
    runs, ready = 0, False
    while True:
        _, status = os.waitpid(kid, WALL)
        if os.WIFSIGNALED(status):
            return os.WTERMSIG(status)
        if os.WIFEXITED(status):
            return 0
        sig, pass_on = os.WSTOPSIG(status), 0
        if sig == signal.SIGTRAP | 0x80:
            ptrace(GETREGS, kid, 0, at)
            entry = regs[RAX] == 2**64 - 38
            if entry and regs[NR] == 16 and regs[RSI] == KVM_RUN:
                runs += 1
                if runs == 1:
                    text = Path(f'/proc/{kid}/status').read_text().split()
                    check(text[text.index('NoNewPrivs:') + 1] == '1' and
                          text[text.index('Seccomp:') + 1] == '2', 'guest ran without the filter')
                ready = call is not None and runs == 50
                if ready and call != 'i386':
                    regs[NR] = call[0]
                    for slot, value in zip((RDI, RSI, RDX, R10), (*call[1:], 0, 0, 0, 0)):
                        regs[slot] = value % 2**64
                    ptrace(SETREGS, kid, 0, at)
            elif not entry and ready and call == 'i386':
                # Number 3 is close on x86-64 and read on i386. Only the
                # architecture word tells the filter which one this is.
                regs[RIP] -= 2
                regs[RAX] = 3
                word = int.from_bytes(b'\xcd\x80' + b'\x0f\x0b' * 3, 'little')
                ptrace(POKE, kid, regs[RIP], ctypes.c_long(word).value)
                ptrace(SETREGS, kid, 0, at)
                ready = False
        elif status >> 16 == 0:
            pass_on = sig
        ptrace(SYSCALL, kid, 0, pass_on)


def run(launcher, call):
    args = ['--memory', 256, '--wall-ms', 12000, *python_image(),
            "import os\nfor i in range(400): os.sched_yield(); os.write(1,b'.')"]
    with Pair(launcher, args) as pair:
        got = drive(supervisor(pair.pid), call)
        for s in (pair.a, pair.b):
            s.stdin.close()
        return got, pair.wait(TIMEOUT)


def main():
    launcher = Path(sys.argv[1]).resolve(strict=True)
    got, result = run(launcher, None)
    check(got == 0 and result == 0, f'unchanged run: {got} {result}')
    print('PASS: unchanged run ends normally under the filter')
    for name, call in [*CALLS.items(), ('i386 call', 'i386')]:
        got, result = run(launcher, call)
        check(got == signal.SIGSYS, f'{name}: signal {got}, {result}')
        check(result == 126, f'{name}: launch status {result}')
    print(f'PASS: {len(CALLS) + 1} forbidden calls each kill the supervisor, launch reports 126')


if __name__ == '__main__':
    main()
