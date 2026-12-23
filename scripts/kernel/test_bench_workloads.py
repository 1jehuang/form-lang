import hashlib
import subprocess
import unittest
from unittest.mock import patch

import bench_workloads as bench


class Workloads(unittest.TestCase):
    runners = {'native': None, 'kernel': 'candidate', 'baseline': 'reference'}

    @patch.object(bench.subprocess, 'run')
    def test_rotation_and_digest(self, run):
        run.return_value = subprocess.CompletedProcess([], 0, b'ready\n', b'')
        result = bench.measure(next(bench.jobs()), self.runners, 3)
        a, b, c = '/usr/bin/echo', 'candidate', 'reference'
        self.assertEqual([call.args[0][0] for call in run.call_args_list],
                         [a, b, c, b, c, a, c, a, b])
        self.assertEqual(result['stdout_sha256'], hashlib.sha256(b'ready\n').hexdigest())
        self.assertEqual([len(v) for v in result['ns'].values()], [3]*3)
        self.assertEqual([len(v) for v in result['cpu_ns'].values()], [3]*3)
        self.assertEqual(set(result['median_cpu_ns']), set(self.runners))

    @patch.object(bench.subprocess, 'run')
    def test_reject_bad_baseline(self, run):
        good = subprocess.CompletedProcess([], 0, b'ready\n', b'')
        for rc, out, err in [(0, b'ready', b''), (1, b'ready\n', b''), (0, b'ready\n', b'warning')]:
            run.side_effect = [good, good, subprocess.CompletedProcess([], rc, out, err)]
            with self.assertRaisesRegex((ValueError, RuntimeError), 'echo/baseline'):
                bench.measure(next(bench.jobs()), self.runners, 1)

    @patch.object(bench.subprocess, 'run')
    def test_reject_wrong_compressed_input(self, run):
        run.return_value = subprocess.CompletedProcess([], 0, bench.gzip.compress(b'wrong'), b'')
        jobs = bench.jobs()
        next(jobs)
        with self.assertRaisesRegex(ValueError, 'round trip'):
            bench.measure(next(jobs), self.runners, 1)
