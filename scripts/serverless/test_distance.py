"""Check translation against an independent bit oracle and run real socket jobs."""
import json
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import tempfile
import unittest

from endpoint import translate
from ingress import init


def packet(epoch, a, b):
    return json.dumps({'epoch': epoch, 'hamming': [a, b]}).encode()


class Distance(unittest.TestCase):
    def test_byte_encoding(self):
        for x in range(256):
            for y in range(256):
                req = translate(packet(17, f'{x:02X}', f'{y:02x}'))
                expected = bytes(int(i != j) for i, j in zip(f'{x:08b}', f'{y:08b}'))[::-1]
                self.assertEqual(req, {'epoch': 17, 'input': 0, 'program': expected.hex()})

    def test_reject_noncanonical_input(self):
        for pair in [None, True, 0, 'ff', [], ['00'], ['01', '02', '03'],
                     [False, '01'], ['01', ''], ['0', '0'], ['ab cd ', '123456'],
                     ['0x00', '01ff'], ['00'*32, 'ff'*32]]:
            with self.subTest(pair=pair), self.assertRaises(ValueError):
                translate(json.dumps({'epoch': 0, 'hamming': pair}).encode())

    def test_supervisor(self):
        requests = [packet(0, 'ab', 'zz'), packet(0, '00', 'ff'), packet(0, '00', 'ff'),
                    packet(1, '', ''), packet(2, 'f00f', 'f03c'), packet(3, '00'*31, 'ff'*31),
                    packet(4, 'ff', 'ff')]
        # 8 + 0 + 16 + 248 = 272. Zero distance still requires fuel.
        with tempfile.TemporaryDirectory() as tmp, socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as listener:
            root = Path(tmp)
            lane = root / f'{os.getuid()}.db'
            init(lane, 272)
            address = str(root / 'distance.sock')
            listener.bind(address)
            listener.listen(2)
            cmd = [sys.executable, Path(__file__).with_name('supervisor.py'), root,
                   '--requests', str(len(requests))]
            replies = []
            with subprocess.Popen(cmd, stdin=listener) as server:
                try:
                    for data in requests:
                        with socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET) as client:
                            client.settimeout(50)
                            client.connect(address)
                            client.sendall(data)
                            replies.append(json.loads(client.recv(256)))
                    self.assertEqual(server.wait(5), 0)
                finally:
                    if server.poll() is None:
                        server.terminate()
            expected = [None, 8, None, 0, 4, 248, None]
            self.assertEqual(replies, [{'status': 'rejected'} if n is None else
                                       {'status': 'result', 'value': n} for n in expected])
            with sqlite3.connect(lane) as db:
                self.assertEqual(db.execute('SELECT epoch, fuel FROM lane').fetchall(), [('4', '0')])


if __name__ == '__main__':
    unittest.main()
