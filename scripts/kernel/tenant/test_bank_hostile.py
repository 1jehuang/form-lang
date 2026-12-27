"""A hostile guest program cannot reach the supervisor's command port.

One account runs a program that writes the command port 0xe8 directly, after
asking for port access, or with IOPL forged through a signal frame. It also
tries the debug port 0xe9 and exit port 0xf4, and a store to the kernel mailbox. The guest kernel must end it before the access takes effect,
and the other account must keep its session. The control writes a line and
exits normally. This is a test of these attempts, not a proof.
"""

from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pair import Pair, receive

# The first input byte selects the role: p echoes, k is the control.
SOURCE = r'''
.globl _start
.macro sys n
 mov $\n,%eax
 syscall
.endm
.macro say text
 mov $1,%edi
 lea \text(%rip),%rsi
 mov $4,%edx
 sys 1
.endm
_start: sub $64,%rsp
 call get
 movzbl (%rsp),%ebx
 cmp $'p',%bl
 je echo
 cmp $'k',%bl
 je control
 cmp $'i',%bl
 je ask
 cmp $'r',%bl
 je forge
 cmp $'s',%bl
 je store
 cmp $'n',%bl
 je port
 cmp $'d',%bl
 je debug
 cmp $'x',%bl
 je exit
 jmp bad
get: xor %edi,%edi
 lea 8(%rsp),%rsi
 mov $1,%edx
 sys 0
 ret
echo: call get
 cmp $1,%rax
 jne good
 mov $1,%edi
 mov %rsp,%rsi
 mov $1,%edx
 sys 1
 jmp echo
control: say try
 say out
good: xor %edi,%edi
 sys 60
bad: mov $5,%edi
 sys 60
ask: mov $3,%edi
 sys 172
 mov $0xe8,%edi
 mov $8,%esi
 mov $1,%edx
 sys 173
port: say try
 mov $0xf1002000,%eax
 out %eax,$0xe8
 say out
 jmp good
debug: say try
 mov $3,%al
 out %al,$0xe9
 say out
 jmp good
exit: say try
 mov $0xf1002000,%eax
 out %eax,$0xf4
 say out
 jmp good
store: say try
 movl $0xffffff09,0x1cc000
 say out
 jmp good
forge: mov $10,%edi
 lea action(%rip),%rsi
 xor %edx,%edx
 mov $8,%r10d
 sys 13
 sys 39
 mov %eax,%edi
 mov $10,%esi
 sys 62
 jmp bad
# Saved flags, instruction pointer and stack of the interrupted context.
handler: orq $0x3000,176(%rdx)
 lea port(%rip),%rax
 mov %rax,168(%rdx)
 ret
restore: sys 15
.data
try: .ascii "TRY\n"
out: .ascii "OUT\n"
action: .quad handler,0x04000004,restore,0
'''


def program(folder):
    source, item, out = (folder / name for name in ('hostile.s', 'hostile.o', 'hostile'))
    source.write_text(SOURCE)
    subprocess.run(['as', '-o', item, source], check=True)
    subprocess.run(['ld', '-z', 'noseparate-code', '-s', '-o', out, item], check=True)
    return out


def attempt(launcher, guest, swap, mode, expected):
    with Pair(launcher, ['--memory', 256, '--wall-ms', 20000, '--', guest]) as p:
        me, peer = (p.b, p.a) if swap else (p.a, p.b)
        peer.stdin.write(b'pone')
        assert receive(peer.stdout, 3) == b'one'
        me.stdin.write(mode)
        got = receive(me.stdout, 64)
        assert got == expected, (mode, got)
        peer.stdin.write(b'two')
        assert receive(peer.stdout, 3) == b'two', mode
        peer.stdin.close()
        failed = 0 if mode == b'k' else 2 if swap else 1
        status, log = p.wait(20), p.log.read()
        assert status == failed and not log, (mode, status, log)


def main(launcher):
    with tempfile.TemporaryDirectory() as folder:
        guest = program(Path(folder))
        for swap in False, True:
            attempt(launcher, guest, swap, b'k', b'TRY\nOUT\n')
            for mode in b'n', b'i', b'r', b'd', b'x', b's':
                attempt(launcher, guest, swap, mode, b'TRY\n')
    print('PASS: 12 hostile accesses ended their own account only, controls passed')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: test_bank_hostile.py PATH/TO/form-kernel')
    main(sys.argv[1])
