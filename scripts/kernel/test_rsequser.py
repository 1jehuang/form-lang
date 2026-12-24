"""Freestanding x86-64 Linux/guest rseq comparison and admission tests."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'

# Static _start avoids a loader/libc TLS registration and GLIBC_TUNABLES.
# There is no syscall inside the critical section. Only redirection exits it.
PROBE = r'''
.section .rodata
.p2align 5
cs:
    .long 0, 0
    .quad begin, commit-begin, abort_ip
act:
    .quad handler, 0x04000000, restorer, 0
periodic:
    .quad 0, 20000, 0, 20000
message:
    .ascii "RSEQ OK\n"
.data
.p2align 5
area:
    .long -1, -1
    .quad 0
    .long 0, -1, -1, 123
other:
    .zero 32
signals:
    .quad 0
.text
.macro check ptr, size, flags, sig, expected
    inc %r12
    mov $334, %eax
    mov $\ptr, %rdi
    mov $\size, %rsi
    mov $\flags, %rdx
    mov $\sig, %r10
    syscall
    cmp $\expected, %rax
    jne fail
.endm
.global _start
_start:
    xor %r12, %r12
    xor %r13, %r13
    check area, 32, 1, 42, -22
    check area, 31, 0, 42, -22
    check area+1, 32, 0, 42, -22
    check area, 32, 4, 42, -22
    check 0, 32, 0, 42, -14
    check area, 0x100000020, 0x100000000, 0x153053053, 0
    inc %r12
    mov area(%rip), %eax
    cmp area+4(%rip), %eax
    jne fail
    test %eax, %eax
    js fail
    cmpl $0, area+20(%rip)
    jl fail
    cmpl $123, area+28(%rip)
    jne fail
    check area, 32, 0, 0x53053053, -16
    check other, 32, 0, 0x53053053, -22
    check area, 32, 0, 42, -1
    check area, 32, 1, 42, -1
    check other, 32, 1, 0x53053053, -22
    inc %r12
    mov $13, %eax
    mov $14, %edi
    mov $act, %esi
    xor %edx, %edx
    mov $8, %r10d
    syscall
    test %rax, %rax
    jne fail
    inc %r12
    mov $38, %eax
    xor %edi, %edi
    mov $periodic, %esi
    xor %edx, %edx
    syscall
    test %rax, %rax
    jne fail
    inc %r12
    movq $cs, area+8(%rip)
begin:
    pause
    jmp begin
commit:
    ud2
    .long 0x53053053
abort_ip:
    cmpq $0, area+8(%rip)
    jne fail
    inc %r13
    cmp $1, %r13
    jne fail
    # Outside the interval a signal must clear but not redirect.
    movq $cs, area+8(%rip)
    mov signals(%rip), %r14
wait_outside:
    pause
    cmp signals(%rip), %r14
    je wait_outside
    cmpq $0, area+8(%rip)
    jne fail
    check area, 32, 1, 0x53053053, 0
    inc %r12
    cmpl $-1, area+4(%rip)
    jne fail
    check area, 32, 1, 0x53053053, -22
    check other, 32, 0, 42, 0
    check other, 32, 1, 42, 0
    mov $1, %eax
    mov $1, %edi
    mov $message, %esi
    mov $8, %edx
    syscall
    xor %r12, %r12
fail:
    mov $60, %eax
    mov %r12, %rdi
    syscall
handler:
    cmpq $0, area+8(%rip)
    jne fail
    incq signals(%rip)
    ret
restorer:
    mov $15, %eax
    syscall
'''


class RseqUser(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def compile_probe(self):
        binary = self.cwd / 'rseq'
        subprocess.run(['cc', '-nostdlib', '-static', '-no-pie', '-x', 'assembler',
                        '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self, binary):
        data = subprocess.check_output([binary], cwd=self.cwd, timeout=10)
        self.assertEqual(data, b'RSEQ OK\n')
        return data

    def test_native(self):
        self.native(self.compile_probe())

    def test_guest(self):
        binary = self.compile_probe()
        expected = self.native(binary)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/rseq', binary, '--', '/rseq'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_mutations(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'Robust.form'
        flow = self.cwd / 'RobustFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_bytes() for p in (profile, source, flow))

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Robust.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)

        def repin():
            profile.write_bytes(original)
            stale = check()
            self.assertEqual(stale.returncode, 1)
            digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                  rb'([0-9a-f]{64})\n', stale.stderr)
            self.assertIsNotNone(digest, stale.stderr)
            self.assertEqual(frame.read_bytes(), good)
            new, count = re.subn(rb'(?m)^module Robust [0-9a-f]{64}$',
                                 b'module Robust ' + digest[1], original)
            self.assertEqual(count, 1)
            profile.write_bytes(new)

        cases = [
            ('Call', b'if v != 1 goto unsupported', b'if v != 2 goto unsupported',
             b'eq n one', b'eq n (lit 0x2)'),
            ('Call', b'if v != area goto invalid', b'if v != v goto invalid',
             b'eq prior area', b'eq prior prior'),
            ('Call', b'if v != 32 goto invalid', b'if v != 31 goto invalid',
             b'eq (low len) size', b'eq (low len) (lit 0x1f)'),
            ('Call', b'v = area & 31', b'v = area & 15',
             b'band area (lit 0x1f)', b'band area (lit 0xf)'),
            ('Call', b'if v != sig goto denied', b'if v != v goto denied',
             b'eq saved sig', b'eq saved saved'),
            ('Interrupt', b'if span >= v goto bad', b'if span >= start goto bad',
             b'lt span (sat top start)', b'lt span start'),
            ('Interrupt', b'if v != t goto bad', b'if v != v goto bad',
             b'eq actual saved', b'eq actual actual'),
            ('Interrupt', b'call userOk v 5 0', b'call userOk v 4 0',
             b'checked sig (lit 0x5)', b'checked sig (lit 0x4)'),
            ('Interrupt', b'if v >= span goto done', b'if v >= target goto done',
             b'lt pc stop', b'lt pc target'),
            ('Interrupt', b'if target < span goto bad', b'if target < start goto bad',
             b'lt target stop bad outside', b'lt target start bad outside'),
            ('Interrupt', b'v = load64 cs\n', b'v = load32 cs\n',
             b'read64 cs z', b'read32 cs z'),
        ]
        for suffix, old, new, before, after in cases:
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 1)
                self.assertEqual(plan.count(before), 1)
                source.write_bytes(code.replace(old, new))
                flow.write_bytes(plan)
                repin()
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration ArchFlow_rseq{suffix} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)
                # Also change the declared behavior. It must still violate
                # the independently stated write-admission contract.
                flow.write_bytes(plan.replace(before, after))
                repin()
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration Rq{suffix}Guard failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
