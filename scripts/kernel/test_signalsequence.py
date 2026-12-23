"""Signal delivery must snapshot the redirected IP on a single CPU."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
# No libc registration. The interval starts at the return IP of kill.
PROBE = r'''
.data
.balign 32
area: .zero 32
cs: .quad 0, begin, finish-begin, abort
act: .quad handler, 0x4000004, restore, 0
seen: .quad 0
msg: .ascii "abort\n"
.text
.global _start
_start:
    mov $13,%eax
    mov $10,%edi
    lea act(%rip),%rsi
    xor %edx,%edx
    mov $8,%r10d
    syscall
    test %rax,%rax
    jne fail
    mov $334,%eax
    lea area(%rip),%rdi
    mov $32,%esi
    xor %edx,%edx
    mov $0x53053053,%r10d
    syscall
    test %rax,%rax
    jne fail
    mov $39,%eax
    syscall
    mov %rax,%rdi
    mov $10,%esi
    mov $62,%eax
    movq $cs,area+8(%rip)
    syscall
begin:
    jmp fail
finish:
    .long 0x53053053
abort:
    cmpq $1,seen(%rip)
    jne fail
    mov $1,%eax
    mov $1,%edi
    lea msg(%rip),%rsi
    mov $6,%edx
    syscall
    xor %edi,%edi
    jmp quit
handler:
    cmpq $0,area+8(%rip)
    jne fail
    cmpq $abort,168(%rdx)
    jne fail
    movq $1,seen(%rip)
    ret
restore:
    mov $15,%eax
    syscall
fail:
    mov $1,%edi
quit:
    mov $60,%eax
    syscall
'''


class SignalSequence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'sequence'
        subprocess.run(['cc', '-nostdlib', '-static', '-no-pie', '-x', 'assembler',
                        '-', '-o', binary], input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=10)
        self.assertEqual(native, b'abort\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/sequence', binary, '--', '/sequence'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_gate(self):
        for name in ('Architecture', 'Delivery', 'DeliveryFlow', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        frame = self.cwd / 'frame'
        arch = self.cwd / 'Architecture.form'
        pinned = arch.read_text()

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Delivery.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        good = check()
        self.assertEqual(good.returncode, 0, good.stderr)
        verified = frame.read_bytes()
        self.assertTrue(verified)
        for paired in (False, True):
            with self.subTest(paired=paired):
                arch.write_text(pinned)
                source = self.cwd / 'Delivery.form'
                source.write_text((HERE / source.name).read_text().replace(
                    'if t != 0 goto bad\nsnapshot:', 'if t != 1 goto bad\nsnapshot:'))
                if paired:
                    flow = self.cwd / 'DeliveryFlow.form'
                    flow.write_text(flow.read_text().replace('eq rc (lit 0x0)', 'eq rc (lit 0x1)', 1))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                arch.write_text(re.sub(r'(?m)^module Delivery [0-9a-f]{64}$',
                                       'module Delivery ' + digest[1].decode(), pinned))
                rejected = check()
                expected = 'DeliveryGate' if paired else 'ArchFlow_deliverFrame'
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {expected} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), verified)
