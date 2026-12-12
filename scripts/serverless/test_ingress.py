import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from ingress import init, invoke


class Service(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name) / 'private.db'
        init(self.path, 2)
        self.request = {'epoch': 0, 'input': 41, 'program': '01'}

    def test_restart(self):
        def run(*lines):
            result = subprocess.check_output([sys.executable, Path(__file__).with_name('ingress.py'), self.path],
                                             input=b'\n'.join(lines) + b'\n', timeout=30)
            return [json.loads(row) for row in result.splitlines()]
        call = json.dumps(self.request).encode()
        self.assertEqual(run(call), [{'status': 'result', 'value': 42}])
        self.assertEqual(run(call, b'{"epoch":1,"cancel":true}',
                             b'{"epoch":2,"program":"ff","input":0}',
                             b'{"epoch":3,"program":"01","input":0}'),
                         [{'status': s} for s in ['rejected','cancelled','invalid','rejected']])
        with self.assertRaises(FileExistsError):
            init(self.path, 10)

    def test_replays(self):
        with ThreadPoolExecutor(8) as pool:
            replies = list(pool.map(lambda _: invoke(self.path, self.request, lambda *_: [42,255]), range(16)))
        self.assertEqual(sum(r['status'] == 'result' for r in replies), 1)
        self.assertEqual(sum(r['status'] == 'rejected' for r in replies), 15)

    def test_failure(self):
        with self.assertRaises(RuntimeError):
            invoke(self.path, self.request, lambda *_: [42, 0])
        self.assertEqual(invoke(self.path, self.request)['status'], 'rejected')

    def test_invalid(self):
        for fields in [{'owner': 1}, {'epoch': False}, {'program': 'ff'*257}, {'program': 'zz'},
                       {'input': 256}, {'input': -1}, {'program': '010101'}, {'program': '0'}]:
            self.assertEqual(invoke(self.path, self.request | fields)['status'], 'rejected')
        self.assertEqual(invoke(self.path, {'epoch': 0, 'cancel': True})['status'], 'cancelled')


if __name__ == '__main__':
    unittest.main()
