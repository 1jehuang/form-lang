"""Mailbox proof regressions. No guest execution or image build."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


class DeviceProof(unittest.TestCase):
    def test_native_bank(self):
        # Standalone control only. The production frame is checked separately.
        import ctypes as C
        source = (HERE / 'Device.form').read_text()
        entries = source[source.index('space bankMounted'):source.index('proc fdTransfer')]
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            (root / 'Control.form').write_text('system\n' + entries + '''
space burstEnabled 8
space arena 64
space calls 8
proc burstBytes x
local p
p = addr calls
store64 p x
return 0
end
proc kCopy a b n
return 0
end
proc control enabled flag which
local p rc v
p = addr calls
store64 p 0
p = addr burstEnabled
store8 p enabled
p = addr arena
store64 p flag 48
p = addr deviceRecord
store64 p 0
p = addr twinPage
store64 p 0
if which == 0 goto io
if which == 1 goto door
p = p + 770048
door:
store64 p 0
rc = call twinDoor 9 p
if rc != 0 goto fail
goto inspect
io:
rc = call devIO 5 0 0 0 0
p = addr deviceRecord
inspect:
v = load64 p
if v != 0 goto sent
p = addr calls
v = load64 p
if v != 0 goto fail
return rc
sent:
p = addr calls
v = load64 p
if v == 0 goto fail
return 1
fail:
return 2
end
''')
            for cmd in ([FORM, '--assembly', 'Control.form', 'control.s', '--unverified'],
                        ['as', 'control.s', '-o', 'control.o'],
                        ['ld', '-shared', '-Bsymbolic', '-z', 'noexecstack', 'control.o', '-o', 'control.so']):
                subprocess.run(cmd, cwd=root, check=True, timeout=30)
            control = C.CDLL(str(root / 'control.so')).control
            control.argtypes = [C.c_uint64] * 3
            control.restype = C.c_int64
            for which in (0, 1, 2):
                for enabled, flag in ((0, 0), (1, 1), (1, 1 << 63), (1, 0)):
                    expected = 1 if enabled and not flag else (0 if which else -38)
                    self.assertEqual(control(enabled, flag, which), expected)

    def test_repinned_mailboxes(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for peer in HERE.glob('*.form'):
                shutil.copyfile(peer, root / peer.name)
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check(module='Device'):
                return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                      cwd=root, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for segment, before, after in (
                ('bank', 'v = load64 p 48', 'v = load64 p 40'),
                ('devIO', 'n > 16384', 'n > 16385'),
                ('devIO', 'buf == 0', 'buf == 1'),
                ('devIO_header', 'store64 p n 32', 'store64 p n 24'),
                ('devIO_header', 'kCopy data buf n', 'kCopy buf data n'),
                ('devIO_send', 'v = p | 0x80000000', 'v = p | 0xc0000000'),
                ('devIO_send', 'rc > n', 'rc > buf'),
                ('devIO_send', 'kCopy buf data rc', 'kCopy buf data n'),
                ('twinDoor', 'store64 page 0 32', 'store64 page 0 24'),
                ('twinDoor', '0xc0000000', '0x80000000'),
                ('twinDoor', 'v >= 778240', 'v >= 245760'),
                ('twinDoor', 'v & 8191', 'v & 16383'),
                ('twinDoor', 'addr twinPage', 'addr deviceRecord'),
                ('both', 'kCopy buf data rc', 'kCopy buf data n'),
            ):
                with self.subTest(segment=segment, mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'Device.form').read_text()
                    self.assertEqual(source.count(before), 2 if segment == 'bank' else 1)
                    (root / 'Device.form').write_text(source.replace(before, after))
                    plan = (HERE / 'DeviceFlow.form').read_text()
                    declaration = 'ArchFlow_' + segment
                    if segment == 'bank':
                        # Only entry and twinDoor read through p. The send cut uses rc.
                        first, send, door, tail = plan.split('read64 bank (lit 0x30)')
                        plan = (first + 'read64 bank (lit 0x28)' + send +
                                'read64 bank (lit 0x30)' + door + 'read64 bank (lit 0x28)' + tail)
                        declaration = 'DG'
                    if segment == 'both':
                        plan = plan.replace('copy buf data rc', 'copy buf data n')
                        declaration = 'DeviceVisible'
                    (root / 'DeviceFlow.form').write_text(plan)
                    # Twin imports DeviceLaw, which depends on DeviceFlow. A
                    # coordinated flow edit changes both approvals. Require both
                    # stale rejections before testing the unchanged theorem.
                    modules = ('Device', 'Twin') if segment in ('bank', 'both') else ('Device',)
                    for module in modules:
                        stale = check(module)
                        self.assertEqual(stale.returncode, 1)
                        digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                              stale.stderr)
                        self.assertIsNotNone(digest, stale.stderr)
                        self.assertEqual(frame.read_bytes(), good)
                        prefix = f'module {module} '.encode('ascii')
                        updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$',
                                                 prefix + digest[1], profile.read_bytes())
                        self.assertEqual(count, 1)
                        profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    if before == 'addr twinPage':
                        expected = b'undeclared or mismatched architecture call or procedure\n'
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
