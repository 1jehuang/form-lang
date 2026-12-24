"""Host only: checked flow mutations and real clone/eventfd with synthetic ioctls."""
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host, syscall_assembly

FORM = Path(__file__).resolve().parents[2] / 'form'


class PeerWorker(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)
        self.profile = stage_host(self.cwd)

    def invoke(self, *args, check=True):
        return subprocess.run(args, cwd=self.cwd, timeout=90 if args[0] == FORM else 15,
                              capture_output=True, check=check)

    def test_host_flow(self):
        for module in ('RunHost', 'HostFork', 'PeerWorker'):
            self.invoke(FORM, '--proof-frame', '--architecture', architecture(self.profile), module + '.form', 'frame')
        frame = self.cwd / 'frame'
        before = frame.read_bytes()
        source = self.cwd / 'PeerWorker.form'
        original = source.read_text()
        profile = self.profile
        baseline = profile.read_text()

        def check():
            return self.invoke(FORM, '--proof-frame', '--architecture', architecture(profile),
                               source.name, 'frame', check=False)

        for name, old, new in (
            ('peerThread', '0xfee01000', '0xfee00000'),
            ('peerStart', 'store64 p 2', 'store64 p 1'),
            ('peerJoin', '0x4020aea5', '0x4020aea4'),
            ('peerJoin', 'fd token 8 0 0', 'fd token 8 0 1'),
            ('peerJoin', 'if r != 2 goto fail', 'if r != 1 goto fail'),
            ('peerRun', 'load32 run 8', 'load32 run 12'),
            ('peerRun_finish', 'store8 run 1 1', 'store8 run 0 1'),
            ('peerRun_finish', '0xfffffffffffffffc', '0'),
            ('peerLoop_park', 'store64 p r 64', 'store64 p 1 64'),
        ):
            with self.subTest(change=old):
                profile.write_text(baseline)
                source.write_text(original.replace(old, new, 1))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                pin = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(pin, stale.stderr)
                self.assertEqual(frame.read_bytes(), before)
                profile.write_text(re.sub(r'module PeerWorker [0-9a-f]{64}',
                                          'module PeerWorker ' + pin[1].decode(), baseline))
                bad = check()
                self.assertEqual(bad.returncode, 1)
                self.assertEqual(bad.stderr, f'declaration ArchFlow_{name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), before)

    def test_host_barrier(self):
        # Only the two ioctl sites are synthetic. Keep eventfd2/read/write,
        # raw clone stack transition and exit_group real. Never access KVM.
        syscall_assembly(FORM, self.cwd)
        self.invoke('as', '-o', 'sys.o', 'sys.s')
        for module in ('HostFork', 'PeerWorker'):
            path = self.cwd / (module + '.form')
            text = path.read_text()
            if module == 'PeerWorker':
                text = text.replace('system implements BanksProfile', 'system')
                text = text.replace('call runSys cpu', 'call fake cpu').replace('call runSys vm', 'call fake vm')
                path.write_text(text + HARNESS)
            flags = ['--unverified'] if module == 'PeerWorker' else ['--architecture', architecture(self.profile)]
            self.invoke(FORM, '--assembly', path.name, module + '.s', *flags)
            self.invoke('as', '-o', module + '.o', module + '.s')
        self.invoke('ld', '-o', 'probe', 'PeerWorker.o', 'HostFork.o', 'sys.o')
        for mode in range(8):
            with self.subTest(mode=mode):
                self.invoke('./probe', *(['x'] * mode))


HARNESS = '''
space sample 8192
space scenario 8
machine .globl _start
machine _start:
machine mov (%rsp), %rdi
machine call exercise
machine mov %eax, %edi
machine mov $231, %eax
machine syscall
machine ud2

proc fake fd request arg extra nr
local p v mode
p = addr scenario
mode = load64 p
if fd == 111 goto cpu
if fd != 112 goto bad
if request != 0x4020aea5 goto bad
v = load64 arg
if v != 0xfee01000 goto bad
v = load64 arg 8
if v != 32 goto bad
if mode == 8 goto bad
return 1
cpu:
if request != 0xae80 goto bad
p = addr sample
v = load8 p 1
if v == 1 goto complete
store32 p 2 8
store8 p 1 32
store8 p 1 33
store32 p 1 36
if mode == 4 goto input
if mode == 5 goto repeated
if mode == 6 goto bad
return 0
input:
store8 p 0 32
return 0
repeated:
store32 p 2 36
return 0
complete:
if mode == 7 goto bad
v = load64 p 128
v = v + 1
store64 p v 128
return 0xfffffffffffffffc
bad:
return 0xffffffffffffffff
end

proc exercise mode
local p r i
p = addr scenario
store64 p mode
p = addr sample
r = call peerThread 111 p
if r != 1 goto bad
if mode == 2 goto early
i = 0
again:
r = call peerStart
if r != 1 goto bad
if mode == 3 goto twice
r = call peerJoin 112
if mode != 1 goto rejected
if r != 1 goto bad
r = load8 p 1
if r != 0 goto bad
i = i + 1
r = load64 p 128
if r != i goto bad
if i < 4096 goto again
return 0
early:
r = call peerJoin 112
goto rejected
twice:
r = call peerStart
rejected:
if r != 0 goto bad
if mode == 8 goto ok
if mode == 3 goto ok
r = load8 p 1
if r != 0 goto bad
ok:
return 0
bad:
return 1
end
'''

if __name__ == '__main__':
    unittest.main()
