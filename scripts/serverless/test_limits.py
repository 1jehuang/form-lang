"""Host containment controls for the local trusted supervisor."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from ingress import BURST, PERIOD, init, invoke
from paired import bounded


class Limits(unittest.TestCase):
    def setUp(self):
        parent = tempfile.TemporaryDirectory()
        self.addCleanup(parent.cleanup)
        self.account = Path(parent.name) / 'account'
        init(self.account, 0)

    def submit(self, epoch, execute=lambda *_: [0, 255]):
        return invoke(self.account, {'epoch': epoch, 'program': '', 'input': 0}, execute)['status']

    def test_empty_calls_and_cancel(self):
        with patch('ingress.time.time_ns', return_value=5*PERIOD) as clock:
            for epoch in range(BURST):
                self.assertEqual(self.submit(epoch), 'result')
            self.assertEqual(self.submit(BURST), 'rejected')
            clock.return_value = 3*PERIOD
            self.assertEqual(self.submit(BURST), 'rejected')
            clock.return_value = 6*PERIOD - 1
            self.assertEqual(self.submit(BURST), 'rejected')
            clock.return_value += 1
            self.assertEqual(invoke(self.account, {'epoch': BURST, 'cancel': True})['status'], 'cancelled')
            self.assertEqual(self.submit(BURST + 1), 'rejected')

    def test_next_epoch_cannot_overlap(self):
        entered, release = Event(), Event()
        def slow(*_):
            entered.set()
            self.assertTrue(release.wait(5))
            return 0, 255
        with ThreadPoolExecutor(1) as pool:
            future = pool.submit(self.submit, 0, slow)
            try:
                self.assertTrue(entered.wait(5))
                self.assertEqual(self.submit(1), 'rejected')
            finally:
                release.set()
            self.assertEqual(future.result(), 'result')
        self.assertEqual(self.submit(1), 'result')

    def test_private_capture(self):
        code = ('import os; assert os.fstat(1).st_nlink == 0; '
                'print(os.readlink("/proc/self/fd/1"))')
        status, target = bounded([sys.executable, '-c', code], 3, self.account.parent)
        self.assertEqual(status, 0)
        self.assertIn(b'memfd:form-receipts', target)

    def test_guest_limits(self):
        def run(code, timeout=3):
            return bounded([sys.executable, '-c', code], timeout, self.account.parent, vm=True)
        status, data = run('import resource as r,sys; print(sys.stdin.read()=="",'
                           '*[r.getrlimit(k)[0] for k in (r.RLIMIT_CORE,r.RLIMIT_FSIZE,'
                           'r.RLIMIT_NOFILE,r.RLIMIT_AS,r.RLIMIT_CPU)])')
        self.assertEqual((status, data), (0, b'True 0 65536 128 2147483648 3\n'))
        with self.assertRaisesRegex(RuntimeError, 'oversized'):
            run('print("x" * 4097)')
        with self.assertRaises(subprocess.TimeoutExpired):
            run('import time; time.sleep(30)', 1)


if __name__ == '__main__':
    unittest.main()
