"""Host-only transfer checks. No KVM_RUN or guest memory registration."""
import ctypes as C
import fcntl
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

SRC = Path(__file__).resolve().parent
FORM = SRC.parents[1] / 'form'


def snapshot(seed):
    image = bytearray(512)
    struct.pack_into('<HHBBHQQII', image, 0, 0x37f, 0x2800, 0xff, 0, 0x345,
                     0x123456789abc, 0x543210abcdef, 0x3fa0, 0xffff)
    for i in range(8):
        struct.pack_into('<QH', image, 32 + i*16, 0x8123456789abcdef + seed+i, 0x4000+i)
    image[160:416] = bytes((i+seed) % 256 for i in range(256))
    return bytes(image)


class PeerFloat(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.d = Path(temp.name)
        for src in SRC.glob('*.form'):
            shutil.copyfile(src, self.d / src.name)

    def host(self):
        # Only standalone test copies omit the profile. The rejection test
        # below checks the unmodified production closure first.
        for name in ('PeerFloat', 'HostSys'):
            src = (SRC / (name + '.form')).read_text()
            test = self.d / (name + '_test.form')
            test.write_text(src.replace('system implements HostProfile', 'system'))
            subprocess.run([FORM, '--assembly', test, name + '.s', '--unverified'],
                           cwd=self.d, stdout=subprocess.DEVNULL, check=True)
        subprocess.run(['cc', '-shared', '-Wl,-Bsymbolic,-z,noexecstack', 'PeerFloat.s',
                        'HostSys.s', '-o', 'peer.so'], cwd=self.d, check=True)
        lib = C.CDLL(str(self.d / 'peer.so'))
        for fn in (lib.peerFpIn, lib.peerFpOut):
            fn.argtypes = (C.c_long, C.c_void_p)
            fn.restype = C.c_long
        return lib

    def test_failure(self):
        lib = self.host()
        original = b'X'*512 + snapshot(3)[:416] + b'Y'*96
        buf = C.create_string_buffer(original, 1024)
        self.assertEqual(lib.peerFpIn(-1, buf), 0)
        saved = (C.c_char * 4096).in_dll(lib, 'peerFpSet').raw
        self.assertEqual(saved, snapshot(3) + b'\x03' + bytes(3583))
        self.assertEqual(lib.peerFpOut(-1, buf), 0)
        self.assertEqual(buf.raw, original)

    def test_control_only(self):
        try:
            kvm = os.open('/dev/kvm', os.O_RDWR)
        except OSError as e:
            self.skipTest(str(e))
        self.addCleanup(os.close, kvm)
        if not fcntl.ioctl(kvm, 0xae03, 55):
            self.skipTest('no KVM_CAP_XSAVE')
        vm = fcntl.ioctl(kvm, 0xae01, 0)
        self.addCleanup(os.close, vm)
        if fcntl.ioctl(vm, 0xae03, 208) > 65536:
            self.skipTest('unsupported XSAVE extent')
        cpu = fcntl.ioctl(vm, 0xae41, 0)
        self.addCleanup(os.close, cpu)
        lib = self.host()
        for seed in (19, 77):
            image = snapshot(seed)
            buf = C.create_string_buffer(b'A'*512 + image, 1024)
            self.assertEqual(lib.peerFpIn(cpu, buf), 1)
            buf.raw = b'B'*1024
            self.assertEqual(lib.peerFpOut(cpu, buf), 1)
            self.assertEqual(buf.raw, b'B'*512 + image[:416] + b'B'*96)

    def test_repinned(self):
        profile = self.d / 'HostProfile.form'
        src = self.d / 'PeerFloat.form'
        frame = self.d / 'frame'
        pins, original = profile.read_text(), src.read_text()

        def check():
            return subprocess.run([FORM, '--proof-frame', src, frame], cwd=self.d,
                                  capture_output=True, text=True)

        result = check()
        self.assertEqual(result.returncode, 0, result.stderr)
        good = frame.read_bytes()
        for before, after, proc in (
                ('i < 416', 'i < 408', 'Copy_walk'),
                ('store64 p 3', 'store64 p 1', 'In'),
                ('0x5000aea5', '0x9000aea4', 'In'),
                ('call peerFpCopy buf p', 'call peerFpCopy p buf', 'Out'),
                ('0x9000aea4', '0x5000aea5', 'Out'),
                ('buf = buf + 512\ncall peerFpCopy buf p',
                 'buf = buf + 504\ncall peerFpCopy buf p', None)):
            with self.subTest(before=before):
                profile.write_text(pins)
                src.write_text(original.replace(before, after))
                expected = f'ArchFlow_peerFp{proc}'
                if proc is None:
                    # Coordinate a wrong destination with its exact plan.
                    # The independent authorization law must still reject.
                    flow = self.d / 'PeerFloatFlow.form'
                    flow.write_text(flow.read_text().replace('plus buf (lit 0x200)',
                                                             'plus buf (lit 0x1f8)', 1))
                    expected = 'peerFpAuthorization'
                stale = check()
                self.assertEqual(stale.returncode, 1)
                match = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(match, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                profile.write_text(re.sub(r'(?m)^module PeerFloat [0-9a-f]{64}$',
                                          'module PeerFloat ' + match[1], pins))
                bad = check()
                self.assertEqual(bad.returncode, 1)
                self.assertEqual(bad.stderr, f'declaration {expected} failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
