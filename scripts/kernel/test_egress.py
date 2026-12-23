"""Host-only Linux AMD64 mediator regression. Never boots or admits a guest."""
import ctypes as C
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parent
IP = '127.0.0.2'
ADDR = int.from_bytes(socket.inet_aton(IP), 'little')


class Egress(unittest.TestCase):
    def setUp(self):
        self.build_gate()

    def build_gate(self, fault=None):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        form = os.environ.get('FORM', ROOT.parents[1] / 'form')
        subprocess.run([form, '--check', ROOT / 'EgressLaw.form'], check=True,
                       stdout=subprocess.DEVNULL)
        # Standalone translation only, not release evidence. Reuse the exact
        # launcher syscall trampoline without linking the launcher entry point.
        for name in ('Words.form', 'PolicyFlow.form', 'EgressLaw.form',
                     'EgressFlow.form', 'EgressGuard.form', 'EgressBudget.form'):
            (work / name).write_bytes((ROOT / name).read_bytes())
        gate = work / 'GateTest.form'
        code = (ROOT / 'Egress.form').read_text()
        if fault:
            self.assertEqual(code.count(fault[0]), 1)
            code = code.replace(*fault)
        gate.write_text(code.replace('system implements HostProfile', 'system'))
        subprocess.run([form, '--assembly', gate, work / 'gate.s',
                        '--unverified'], check=True, stdout=subprocess.DEVNULL)
        source = (ROOT / 'HostSys.form').read_text()
        start = source.index('machine .globl fk_5_runSys')
        end = source.index('machine ret', start) + len('machine ret')
        (work / 'sys.s').write_text(source[start:end].replace('machine ', '') + '\n')
        subprocess.run(['as', 'sys.s', 'gate.s', '-o', 'gate.o'], cwd=work, check=True)
        subprocess.run(['ld', '-shared', '-Bsymbolic', '-z', 'noexecstack', 'gate.o',
                        '-o', 'gate.so'], cwd=work, check=True)
        self.lib = C.CDLL(str(work / 'gate.so'))
        self.grant = self.lib.netGrant
        self.grant.argtypes = [C.c_char_p]
        self.grant.restype = C.c_longlong
        self.lib.netIO.argtypes = [C.c_uint64] * 4 + [C.c_void_p]
        self.lib.netIO.restype = C.c_longlong
        self.buf = C.create_string_buffer(16384)

    def io(self, op, a, b=0, n=0):
        return self.lib.netIO(op, a, b, n, self.buf)

    def endpoint(self, listen=True):
        s = socket.socket()
        self.addCleanup(s.close)
        s.settimeout(2)
        s.bind((IP, 0))
        if listen:
            s.listen(32)
        return s, s.getsockname()[1]

    def test_exact_match(self):
        self.assertEqual(self.grant(b'10.1.2.3:443'), 1)
        permit = self.lib.ngPermit
        permit.argtypes = [C.c_uint64] * 3
        permit.restype = C.c_uint64
        ip = 0x0302010a
        self.assertEqual(permit(ip, 443, 0), 1)
        for bit in range(64):
            delta = 1 << bit
            self.assertEqual(permit(ip ^ delta, 443, 0), 0)
            self.assertEqual(permit(ip, 443 ^ delta, 0), 0)
            self.assertEqual(permit(ip ^ delta, 443 ^ delta, 0), 0)

    def test_grammar(self):
        for ip in ['', '1', '1.1.1', '1.1.1.1.1', '1..1.1', '1.1.1.256',
                   '0.0.0.0', '0.1.2.3', '127.0.0.1', '127.0.0.3', '224.0.0.1',
                   '240.0.0.1', '255.255.255.255', '127.00.0.2', ' 1.2.3.4',
                   '+1.2.3.4', 'localhost', '[::1]', '1.2.3.4 ', '1.2.3.4:1']:
            self.assertEqual(self.grant(f'{ip}:80'.encode()), 0, ip)
        for port in ['', '0', '01', '-1', '+1', ' 1', '1 ', '1\n', '65536', '9'*100]:
            self.assertEqual(self.grant(f'{IP}:{port}'.encode()), 0, port)
        for port in [1, 2, 3, 4, 5, 6, 7, 65535]:
            text = f'10.1.2.3:{port}'.encode()
            self.assertEqual(self.grant(text), 1)
            self.assertEqual(self.grant(text), 0)
        self.assertEqual(self.grant(b'10.1.2.3:8'), 0)

    def test_echo(self):
        server, port = self.endpoint()
        _, other = self.endpoint()
        self.assertEqual(self.io(16, ADDR, port), -101)
        self.assertEqual(self.grant(f'{IP}:{port}'.encode()), 1)
        self.assertEqual(self.io(16, ADDR, other), -101)
        self.assertEqual(self.io(16, ADDR + 2**32, port), -101)
        self.assertEqual(self.io(16, ADDR, port + 65536), -101)
        self.assertEqual(self.io(16, ADDR, port, 1), -22)
        h = self.io(16, ADDR, port)
        self.assertGreater(h, 0)
        self.addCleanup(self.io, 21, h)
        for bad in (0, h + 2**32, h + 2**63, 2**64 - 1):
            for op in range(17, 23):
                self.assertEqual(self.io(op, bad), -9)
        peer, _ = server.accept()
        self.addCleanup(peer.close)
        peer.settimeout(2)
        for op, b, n in [(15,0,0), (23,0,0), (81,0,1), (17,1,1), (17,0,0),
                         (18,0,16385), (22,0,2**64-1), (19,1,0), (20,3,0), (21,0,1)]:
            self.assertEqual(self.io(op, h, b, n), -22)
        self.assertEqual(self.lib.netIO(17, h, 0, 1, None), -22)
        self.assertEqual(self.io(18, h, 0, 1), -11)
        self.assertEqual(self.io(19, h), 4)
        self.buf.value = b'echo'
        self.assertEqual(self.io(17, h, 0, 4), 4)
        data = peer.recv(4, socket.MSG_WAITALL)
        self.assertEqual(data, b'echo')
        peer.sendall(data)
        deadline = time.monotonic() + 2
        while not self.io(19, h) & 1:
            self.assertLess(time.monotonic(), deadline)
            time.sleep(.001)
        for op in [22, 18]:
            self.buf.value = b''
            self.assertEqual(self.io(op, h, 0, 4), 4)
            self.assertEqual(self.buf.raw[:4], data)
        self.assertEqual(self.io(20, h, 1), 0)
        self.assertEqual(peer.recv(1), b'')
        self.assertEqual(self.io(17, h, 0, 1), -32)
        peer.shutdown(socket.SHUT_WR)
        deadline = time.monotonic() + 2
        while self.io(18, h, 0, 1) == -11:
            self.assertLess(time.monotonic(), deadline)
        self.assertEqual(self.io(18, h, 0, 1), 0)
        self.assertEqual(self.io(21, h), 0)
        self.assertEqual(self.io(21, h), -9)

    def test_bad_host_results(self):
        server, port = self.endpoint()
        for fault in [('r = call runSys fd p 16 0 42', 'r = 1'),
                      ('r = call runSys fd q u 0 52', 'r = 1'),
                      ('t = load64 q', 't = 0'),
                      ('r = call runSys fd msg flags 0 47', 'r = n + 1')]:
            with self.subTest(fault=fault):
                self.build_gate(fault)
                self.assertEqual(self.grant(f'{IP}:{port}'.encode()), 1)
                before = len(os.listdir('/proc/self/fd'))
                result = self.io(16, ADDR, port)
                if fault[1] == 'r = n + 1':
                    self.assertEqual(result, 1)
                    result = self.io(18, result, 0, 4)
                self.assertEqual(result, -5)
                self.assertEqual(self.io(19, 1), -9)
                self.assertEqual(len(os.listdir('/proc/self/fd')), before)

    def test_limits(self):
        server, port = self.endpoint()
        _, refused = self.endpoint(False)
        for p in [port, refused]:
            self.assertEqual(self.grant(f'{IP}:{p}'.encode()), 1)
        before = len(os.listdir('/proc/self/fd'))
        self.assertEqual(self.io(16, ADDR, refused), -111)
        self.assertEqual(len(os.listdir('/proc/self/fd')), before)
        live = []
        for _ in range(16):
            h = self.io(16, ADDR, port)
            self.assertGreater(h, 0)
            self.addCleanup(self.io, 21, h)
            live.append(h)
            peer, _ = server.accept()
            self.addCleanup(peer.close)
        self.assertEqual(len(set(live)), 16)
        self.assertEqual(self.io(16, ADDR, port), -24)
        for h in live:
            self.assertEqual(self.io(21, h), 0)
        h = self.io(16, ADDR, port)
        self.assertGreater(h, 0)
        self.addCleanup(self.io, 21, h)
        for old in live:
            self.assertEqual(self.io(19, old), -9)
        peer, _ = server.accept()
        self.addCleanup(peer.close)
        peer.sendall(b'x' * 16384)
        # Force a short final iovec and verify that peek charges real bytes.
        self.assertEqual(self.io(17, h, 0, 1), 1)
        self.assertEqual(peer.recv(1), b'\0')
        remaining = 2**24 - 1
        deadline = time.monotonic() + 5
        while remaining:
            self.assertLess(time.monotonic(), deadline)
            rc = self.io(22, h, 0, 16384)
            if rc != -11:
                self.assertGreater(rc, 0)
                self.assertLessEqual(rc, remaining)
                remaining -= rc
        for op in [17, 18, 22]:
            self.assertEqual(self.io(op, h, 0, 1), -122)
        for _ in range(64 - 18):
            self.assertEqual(self.io(16, ADDR, refused), -111)
        self.assertEqual(self.io(16, ADDR, port), -24)
        self.assertEqual(self.io(21, h), 0)


if __name__ == '__main__':
    unittest.main()
