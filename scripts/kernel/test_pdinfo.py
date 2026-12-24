"""Linux pidfd_info layout, lifetime and independent plan mutations."""
import ctypes
import errno
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
INFO = 0xc000ff0b


class ProcessInfo(unittest.TestCase):
    def test_native(self):
        # Use libc rather than fcntl's temporary ioctl buffer for bad pointers.
        ioctl = ctypes.CDLL(None, use_errno=True).ioctl
        buf = ctypes.create_string_buffer(96)
        reader, writer = os.pipe()
        child = os.fork()
        if child == 0:
            os.close(writer)
            os.read(reader, 1)
            os._exit(0)
        os.close(reader)

        def cleanup():
            os.close(writer)
            if not reaped:
                os.waitpid(child, 0)

        reaped = False
        self.addCleanup(cleanup)
        fd = os.pidfd_open(child)
        self.addCleanup(os.close, fd)

        def fail(cmd, pointer, error):
            self.assertEqual(ioctl(fd, cmd, pointer), -1)
            self.assertEqual(ctypes.get_errno(), error)

        def inspect(size):
            buf.raw = bytes(8) + b'\xa5' * 88
            self.assertEqual(ioctl(fd, INFO | size << 16, buf), 0)
            mask, = struct.unpack_from('<Q', buf)
            # Linux may also supply cgroupid. It is not part of this contract.
            self.assertEqual(mask & 3, 3)
            self.assertEqual(struct.unpack_from('<3I', buf, 16), (child, child, os.getpid()))
            self.assertEqual(struct.unpack_from('<8I', buf, 28),
                             (os.getuid(), os.getgid(), os.geteuid(), os.getegid(),
                              os.geteuid(), os.getegid(), os.geteuid(), os.getegid()))
            self.assertEqual(buf.raw[60:size], bytes(size - 60))
            self.assertEqual(buf.raw[size:], b'\xa5' * (96 - size))

        cmd = INFO | 88 << 16
        fail(INFO | 63 << 16, buf, errno.ENOTTY)
        fail(cmd ^ 0x40000000, buf, errno.ENOTTY)
        fail(cmd, None, errno.EINVAL)
        fail(cmd, ctypes.c_void_p(1), errno.EFAULT)
        for size in (64, 72, 80, 88):
            inspect(size)
        os.write(writer, b'x')
        os.waitid(os.P_PID, child, os.WEXITED | os.WNOWAIT)
        inspect(88)
        self.assertEqual(os.waitpid(child, 0), (child, 0))
        reaped = True
        fail(cmd, buf, errno.ESRCH)

    def test_repinned(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        for name in ('Architecture', 'ProcessFD', 'ProcessFDFlow', 'ProcessFDLaw', 'Frame', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcessFD.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, old, new, before, after in (
            ('ArchFlow_pdInfo', 'store32 arg pid 20', 'store32 arg pid 24', None, None),
            ('PDInfo', 'size < 64', 'size < 63', 'lt n (lit 0x40)', 'lt n (lit 0x3f)'),
            ('PDInfo', 'size > 88', 'size > 89', 'lt (lit 0x58) n', 'lt (lit 0x59) n'),
            ('PDInfo', '0xc000ff0b', '0xc000ff0c', '0xc000ff0b', '0xc000ff0c'),
            ('PDInfo', 'userOk arg size 1', 'userOk arg size 0',
             'userOk arg n (lit 0x1)', 'userOk arg n (lit 0x0)'),
            ('PDInfo', 'if x != t goto missing', 'if x != pid goto missing',
             'eq owner t\n      (read64', 'eq owner pid\n      (read64'),
            ('PDInfo', 'if x != pid goto missing', 'if x != x goto missing',
             'eq generation pid', 'eq generation generation'),
            ('PDInfo', 'parent = load64 t 32', 'parent = load64 t 8',
             'read64 t (lit 0x20)', 'read64 t (lit 0x8)'),
            ('PDInfo', 'kZero arg size', 'kZero arg 64', 'kZero arg n', 'kZero arg (lit 0x40)'),
            ('PDInfo', 'store64 arg 3', 'store64 arg 7',
             'write64 arg z (lit 0x3)', 'write64 arg z (lit 0x7)'),
            ('PDInfo', 'store32 arg uid 56', 'store32 arg pid 56',
             'write32 arg (lit 0x38) uid', 'write32 arg (lit 0x38) pid'),
        ):
            with self.subTest(mutation=new):
                profile.write_bytes(pinned)
                for module, a, b in (('ProcessFD.form', old, new), ('ProcessFDFlow.form', before, after)):
                    text = (HERE / module).read_text()
                    if a:
                        self.assertEqual(text.count(a), 1)
                        text = text.replace(a, b)
                    (self.cwd / module).write_text(text)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ProcessFD [0-9a-f]{64}$',
                                         b'module ProcessFD ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
