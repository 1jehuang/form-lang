import array
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import unittest

from endpoint import account, translate
from ingress import init


class Endpoint(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.lane = self.root / f'{os.getuid()}.db'
        init(self.lane, 1024)

    def call(self, data, *, send_fd=False):
        client, server = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        with client, server:
            client.settimeout(45)
            if send_fd:
                client.sendmsg([data], [(socket.SOL_SOCKET, socket.SCM_RIGHTS,
                                        array.array('i', [client.fileno()]))])
            else:
                client.send(data)
            subprocess.run([sys.executable, Path(__file__).with_name('endpoint.py'), self.root],
                           stdin=server, check=True, timeout=45)
            return json.loads(client.recv(256))

    def test_boot_workload(self):
        for epoch, bits in enumerate(['', '101001', '1' * 255, '01' * 127]):
            req = json.dumps({'epoch': epoch, 'bitset': bits}).encode()
            self.assertEqual(self.call(req), {'status': 'result', 'value': bits.count('1')})
            self.assertEqual(self.call(req), {'status': 'rejected'})

    def test_identity_and_framing(self):
        cancel = b'{"epoch":0,"cancel":true}'
        for data in [cancel + b' ' * 1024, b'{"epoch":0,"owner":0,"cancel":true}',
                     b'{"epoch":0,"epoch":0,"cancel":true}', b'{"epoch":0,"bitset":"12"}',
                     b'{"epoch":0,"bitset":"' + b'1'*256 + b'"}']:
            self.assertEqual(self.call(data), {'status': 'rejected'})
        self.assertEqual(self.call(cancel, send_fd=True), {'status': 'rejected'})
        self.assertEqual(self.call(cancel), {'status': 'cancelled'})

    def test_account_protection(self):
        a, b = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        with a, b:
            self.assertEqual(account(self.root, a), self.lane)
            self.root.chmod(0o755)
            self.assertIsNone(account(self.root, a))
            self.root.chmod(0o700)
            self.lane.chmod(0o644)
            self.assertIsNone(account(self.root, a))
            self.lane.chmod(0o600)
            other = self.lane.rename(self.root / 'other.db')
            self.assertIsNone(account(self.root, a))
            self.lane.symlink_to(other)
            self.assertIsNone(account(self.root, a))

    def test_translation(self):
        for n in range(256):
            bits = f'{n:08b}'
            req = translate(json.dumps({'epoch': n, 'bitset': bits}).encode())
            self.assertEqual(bytes.fromhex(req['program']), bytes(map(int, bits)))
            self.assertEqual((req['input'], req['epoch']), (0, n))
