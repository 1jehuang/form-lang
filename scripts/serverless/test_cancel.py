"""Cancel an in-flight job using only the connection which submitted it."""
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import time
import unittest

from ingress import init, invoke


def children(pid):
    return [int(i) for i in Path(f'/proc/{pid}/task/{pid}/children').read_text().split()]


class Cancellation(unittest.TestCase):
    def cancel_at(self, vm):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        lane = root / f'{os.getuid()}.db'
        init(lane, 1)
        request = {'epoch': 0, 'input': 41, 'program': '01'}
        client, server = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        argv = [sys.executable, Path(__file__).with_name('endpoint.py'), root]
        with client, server, subprocess.Popen(argv, stdin=server) as host:
            try:
                client.settimeout(5)
                client.send(json.dumps(request).encode())
                end = time.monotonic() + 20
                stopped = None
                while stopped is None and time.monotonic() < end and host.poll() is None:
                    time.sleep(.001)
                    try:
                        for guardian in children(host.pid):
                            for pid in children(guardian):
                                args = Path(f'/proc/{pid}/cmdline').read_bytes().split(b'\0')
                                if vm:
                                    if Path(os.fsdecode(args[0])).name != 'qemu-system-x86_64':
                                        continue
                                elif b'scripts/kpages/check.py' not in args or not children(pid):
                                    continue
                                # Freeze only this test's checker/VM. Its normal completion
                                # cannot race the abort once it has stopped.
                                fd = os.pidfd_open(pid)
                                self.addCleanup(os.close, fd)
                                signal.pidfd_send_signal(fd, signal.SIGSTOP)
                                stopped = pid
                    except (FileNotFoundError, ProcessLookupError):
                        continue
                self.assertIsNotNone(stopped)
                client.send(b'cancel')
                self.assertEqual(json.loads(client.recv(256)), {'status':'cancelled'})
                self.assertEqual(host.wait(5), 0)
                self.assertFalse(Path(f'/proc/{stopped}').exists())
            finally:
                if host.poll() is None:
                    host.kill()
        self.assertEqual(invoke(lane, request), {'status': 'rejected'})
        self.assertEqual(invoke(lane, request | {'epoch': 1}), {'status': 'rejected'})
        self.assertEqual(invoke(lane, {'epoch': 1, 'cancel': True}), {'status': 'cancelled'})

    def test_live_checker(self):
        self.cancel_at(False)

    def test_live_vm(self):
        self.cancel_at(True)
