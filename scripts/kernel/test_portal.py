"""Host-only mailbox proof and buffer regressions. No VM or real IO."""
import ctypes as C
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

ROOT = Path(__file__).resolve().parent
FORM = Path(os.environ.get('FORM', ROOT.parents[1] / 'form')).resolve()
U = C.c_uint64


class Portal(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.profile = stage_host(self.work)

    def build(self, mode='--proof-frame', output='frame'):
        pin = architecture(self.profile)
        return subprocess.run([FORM, mode, 'Portal.form', output, '--architecture', pin],
                              cwd=self.work, capture_output=True, timeout=120)

    def test_repinned(self):
        self.build().check_returncode()
        frame = self.work / 'frame'
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.profile.read_bytes()
        inputs = {n: (self.work / n).read_text() for n in ('Portal.form', 'PortalFlow.form')}
        for old, new, plan in (
            ('0xffffffff', '0x1ffffffff', None),
            ('0x3fffffff', '0x3ffffffe', None),
            ('rw < 0x100000', 'rw < 0x80000', None),
            ('limit > 0x400000', 'limit > 0x800000', None),
            ('twin < rw', 'device < rw', None),
            ('p & 4095', 'p & 4094', None),
            ('cmd != 3', 'cmd != 2', None),
            ('device - 778240', 'device - 16384', None),
            ('device - 778240', 'device - 245760', ('sat device (lit 0xbe000)', 'sat device (lit 0x3c000)')),
            ('p < twin', 'p < device', None),
            ('p >= device', 'p > device', None),
            ('peerSelect buf p twin', 'peerSelect buf p device', None),
            ('p != device', 'p != twin', None),
            ('0x314f49444d524f46', '0x314f49444d524f47', None),
            ('n > 16384', 'n > 16385', None),
            ('op > 5', 'op > 6', None),
            ('op < 16', 'op < 15', None),
            ('op > 22', 'op > 23', None),
            ('buf + 48', 'buf + 40', None),
            ('buf rc 40', 'buf rc 32', None),
            ('n > 16384', 'n > 16385', ('0x4000) n', '0x4001) n')),
            ('p < twin', 'p < device', ('lt p twin', 'lt p device')),
            ('p >= device', 'p >= twin', ('lt p device', 'lt p twin')),
            ('peerSelect buf p twin', 'peerSelect buf p device', ('peer buf p twin', 'peer buf p device')),
            ('cmd != 2', 'cmd != 1', ('eq cmd (lit 0x2)', 'eq cmd (lit 0x1)')),
        ):
            with self.subTest(change=new, plan=plan):
                self.profile.write_bytes(profile)
                for name, change in [('Portal.form', (old, new)), ('PortalFlow.form', plan)]:
                    text = inputs[name]
                    if change:
                        self.assertEqual(text.count(change[0]), 1)
                        text = text.replace(*change)
                    (self.work / name).write_text(text)
                stale = self.build()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                self.profile.write_bytes(re.sub(rb'(?m)^module Portal [0-9a-f]{64}$',
                                                b'module Portal ' + digest[1], profile))
                rejected = self.build()
                self.assertEqual(rejected.returncode, 1)
                decl = 'PortalChecked' if plan else 'ArchFlow_vmPortal'
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)

    def test_buffers(self):
        self.build('--assembly', 'portal.s').check_returncode()
        (self.work / 'spy.c').write_text('''
#include <stdint.h>
typedef uint64_t U;
U sealRanges[3], seen[7], ack;
static U record(U kind, U op, U a, U b, U n, U ptr) {
    seen[0]++; seen[1]=kind; seen[2]=op; seen[3]=a;
    seen[4]=b; seen[5]=n; seen[6]=ptr; return -38;
}
U fk_5_volIO(U op,U a,U b,U n,U ptr){return record(1,op,a,b,n,ptr);}
U fk_5_ngRoute(U op,U a,U b,U n,U ptr){return record(2,op,a,b,n,ptr);}
U fk_3_peerSelect(U ptr,U p,U first){
    record(3,p,first,0,0,ptr);
    return p>=first && p-first<95*8192 && !((p-first)&8191) ? ack : 0;
}
''')
        subprocess.run(['cc', '-shared', '-fPIC', '-Wl,-Bsymbolic,-z,noexecstack,-z,defs',
                        'portal.s', 'spy.c', '-o', 'portal.so'], cwd=self.work, check=True)
        lib = C.CDLL(str(self.work / 'portal.so'))
        lib.vmPortal.argtypes = [C.c_void_p, U]
        lib.vmPortal.restype = U
        ranges = (U * 3).in_dll(lib, 'sealRanges')
        seen = (U * 7).in_dll(lib, 'seen')
        ack = U.in_dll(lib, 'ack')
        ram = C.create_string_buffer(1 << 22)
        base = C.addressof(ram)
        device = 0x200000
        twin = device - 95 * 8192
        limit = device + 16432
        request = 0x80000000 | device
        peer = 0xc0000000 | twin
        ranges[:] = [0, twin, limit]
        header = (U * 6).from_buffer(ram, device)
        header[:] = [0x314f49444d524f46, 1, 2**64 - 1, 77, 16384, 42]

        def reject(value):
            seen[0] = 0
            before = list(header)
            self.assertEqual(lib.vmPortal(base, value), 0, hex(value))
            self.assertEqual(seen[0], 0)
            self.assertEqual(list(header), before)

        for value in (device, device | 0x40000000, request | (1 << 32),
                      request + 1, request - 4096, request + 4096, peer - 4096, peer + 1,
                      twin | 0x80000000, device | 0xc0000000, 0xffffffff, 0xbffff000):
            reject(value)
        for rw, end in ((twin + 1, limit), (0xfffff, limit), (twin, 0),
                        (twin, 0x400001), (limit, twin), (twin, limit + 1)):
            ranges[1:] = [rw, end]
            reject(request)
            reject(peer)
        reject(request + 1)  # matches shifted slot but is not aligned
        ranges[1:] = [twin, limit]
        header[0] ^= 1
        reject(request)
        header[0] ^= 1
        for op in (*range(25), 2**64 - 1):
            header[1] = op
            for n in (0, 16384, 16385, 2**64 - 1):
                header[4:] = [n, 42]
                if n > 16384 or not (1 <= op <= 5 or 16 <= op <= 22):
                    reject(request)
                    continue
                seen[0] = 0
                self.assertEqual(lib.vmPortal(base, request), 1)
                self.assertEqual(list(seen), [1, 1 if op <= 5 else 2, *header[1:5], base + device + 48])
                self.assertEqual(header[5], U(-38).value)
        # Portal gates the bank and 4 KiB alignment. The selector owns
        # 8 KiB slot alignment and is stubbed here, not a real AP.
        for lane in range(95):
            for offset in range(0, 8192, 4096):
                p = twin + lane * 8192 + offset
                for result in (0, 1):
                    ack.value = result
                    seen[0] = 0
                    self.assertEqual(lib.vmPortal(base, 0xc0000000 | p), result if not offset else 0)
                    self.assertEqual(list(seen), [1, 3, p, twin, 0, 0, base + p])


if __name__ == '__main__':
    unittest.main()
