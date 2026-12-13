import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
import time
import unittest

from ingress import init
from supervisor import check_listener, run


class Pool(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.sock = socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        self.addCleanup(self.sock.close)
        self.path = str(self.root / 'test.sock')
        self.sock.bind(self.path)
        self.sock.listen(4)
        init(self.root / f'{os.getuid()}.db', 16)

    def client(self):
        s = socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        self.addCleanup(s.close)
        s.settimeout(40)
        s.connect(self.path)
        return s

    def test_wrong_listener_and_capacity(self):
        with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as stream:
            with self.assertRaises(ValueError):
                check_listener(stream)
        for slots in [0, 9]:
            with self.assertRaises(ValueError):
                run(self.sock, self.root, slots, 1)

    def test_capacity_and_drain(self):
        # Use only a private test socket inside a fresh directory. Two idle
        # clients occupy the pool. No process should be created for the third
        # until a slot is freed. Then exercise the actual boot and reply path.
        first, second, third = [self.client() for _ in range(3)]
        argv = [sys.executable, Path(__file__).with_name('supervisor.py'),
                self.root, '--workers', '2', '--requests', '3']
        with subprocess.Popen(argv, stdin=self.sock) as pool:
            try:
                third.send(b'{"epoch":0,"bitset":"1110100"}')
                children = Path(f'/proc/{pool.pid}/task/{pool.pid}/children')
                until = time.monotonic() + 1.5
                while len(children.read_text().split()) < 2 and time.monotonic() < until:
                    time.sleep(.005)
                time.sleep(.08)
                self.assertEqual(len(children.read_text().split()), 2)
                first.close()
                second.send(b'{}')
                self.assertEqual(json.loads(second.recv(1024)), {'status':'rejected'})
                self.assertEqual(json.loads(third.recv(1024)), {'status':'result','value':4})
                self.assertEqual(pool.wait(timeout=5), 0)
            finally:
                if pool.poll() is None:
                    pool.terminate()
