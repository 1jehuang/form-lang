"""Exercise concurrent real workers via private, bounded seqpacket listeners.

Separate account roots represent two deployments under the test UID. This does
not simulate or assert cross-UID authentication with fabricated credentials.
"""
from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import tempfile
import unittest

from ingress import init


class Sessions(unittest.TestCase):
    def setUp(self):
        self.stack = self.enterContext(ExitStack())
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def launch(self, name, fuel, requests):
        root = self.root / name
        root.mkdir(mode=0o700)
        account = root / f'{os.getuid()}.db'
        init(account, fuel)
        listener = self.stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET))
        listener.bind(str(root / 'sock'))
        listener.listen(8)
        worker = self.stack.enter_context(subprocess.Popen([
            sys.executable, Path(__file__).with_name('supervisor.py'), root,
            '--workers', '4', '--requests', str(requests)], stdin=listener))
        self.stack.callback(lambda: worker.terminate() if worker.poll() is None else None)
        return worker, account

    def send(self, path, data):
        s = self.stack.enter_context(socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET))
        s.settimeout(45)
        s.connect(str(path.parent / 'sock'))
        s.sendall(json.dumps(data).encode())
        return s

    @staticmethod
    def record(account):
        with closing(sqlite3.connect(account.as_uri() + '?mode=ro', uri=True)) as db:
            return db.execute('SELECT epoch, fuel FROM lane').fetchone()

    def test_parallel_and_duplicate(self):
        first, a = self.launch('a', 248, 5)
        second, b = self.launch('b', 24, 5)
        requests = []
        for _ in range(4):
            requests.append((self.send(a, {'epoch': 0, 'hamming': ['00'*31,'ff'*31]}),
                             self.send(b, {'epoch': 0, 'bitset': '101'*8})))
        for index, value in enumerate((248,16)):
            replies = [json.loads(pair[index].recv(1024)) for pair in requests]
            self.assertCountEqual(replies, [{'status': 'result','value': value}] +
                                  [{'status':'rejected'}]*3)
        # Same epoch but new program: exhausted accounts must still refuse.
        for path in (a,b):
            reply = self.send(path, {'epoch': 1, 'input': 0, 'program':'01'})
            self.assertEqual(json.loads(reply.recv(1024)), {'status':'rejected'})
        for worker in (first,second):
            self.assertEqual(worker.wait(5), 0)
        self.assertEqual(self.record(a), ('1','0'))
        self.assertEqual(self.record(b), ('1','0'))
