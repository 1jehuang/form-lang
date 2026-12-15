#!/usr/bin/env python3
"""Exercise the priority gate's failure handling without native tool dependencies."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name('check-five-priorities.sh')


class PriorityGateTest(unittest.TestCase):
    def run_case(self, fail='', mutate=False):
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            repo = root / 'repo'
            (repo / 'scripts' / 'formboot').mkdir(parents=True)
            shutil.copy(SCRIPT, repo / 'scripts' / SCRIPT.name)
            bin_dir = root / 'bin'
            bin_dir.mkdir()
            for name in ['lake', 'check-m4-production.sh', 'form-kernel.sh', 'check-boot-refinement.sh',
                         'bootstrap.sh', 'check-native-compiler.sh', 'test.sh']:
                if name == 'lake':
                    path = bin_dir / name
                elif name == 'test.sh':
                    path = repo / 'scripts' / 'formboot' / name
                else:
                    path = repo / 'scripts' / name
                path.write_text('#!/bin/bash\n'
                                'echo "stub $0 $*"\n'
                                '[[ ${MUTATE:-} != yes ]] || echo changed > changed.txt\n'
                                '[[ ${FAIL_GATE:-} != "$(basename "$0")" ]]\n')
                path.chmod(0o755)
            for name in ['test-cold-sources.py', 'test-cold-virt.py', 'check-lean-free.py']:
                path = repo / 'scripts' / name
                path.write_text('import os, sys\n'
                                'from pathlib import Path\n'
                                'name = Path(__file__).name\n'
                                'print(name, *sys.argv[1:])\n'
                                'sys.exit(int(name == os.getenv("FAIL_GATE")))\n')

            def git(*args):
                return subprocess.run(['git', '-C', str(repo), *args],
                                      check=True, capture_output=True)
            git('init', '-q')
            git('add', '.')
            git('-c', 'user.name=Gate Test', '-c', 'user.email=test@example.invalid',
                '-c', 'commit.gpgsign=false', 'commit', '-qm', 'fixture')
            env = {**os.environ, 'PATH': str(bin_dir) + ':' + os.environ['PATH'],
                   'FAIL_GATE': fail, 'MUTATE': 'yes' if mutate else 'no'}
            result = subprocess.run(['bash', str(repo / 'scripts' / SCRIPT.name), str(root / 'reports')],
                                    env=env, text=True, capture_output=True)
            reports = list((root / 'reports').glob('five-priorities.*'))
            self.assertEqual(len(reports), 1)
            summary = (reports[0] / 'results.tsv').read_text()
            self.m1_log = (reports[0] / 'm1.log').read_text()
            return result, summary

    def test_all_gates_run(self):
        result, summary = self.run_case()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(summary.splitlines()), 7)
        self.assertIn('m1\t0\tm1.log', summary)
        self.assertIn('not completion', result.stdout)
        self.assertEqual(self.m1_log.splitlines()[:3], [
            'test-cold-sources.py', 'test-cold-virt.py --controls', 'check-lean-free.py'])

    def test_cold_failures_stop_m1_before_reference(self):
        for name in ['test-cold-sources.py', 'test-cold-virt.py', 'check-lean-free.py']:
            with self.subTest(name=name):
                result, summary = self.run_case(name)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn('m1\t1\tm1.log', summary)
                self.assertTrue(self.m1_log.splitlines()[-1].startswith(name))
                self.assertNotIn('bootstrap.sh', self.m1_log)

    def test_failure_is_retained_and_later_gates_run(self):
        result, summary = self.run_case('check-m4-production.sh')
        self.assertEqual(result.returncode, 1)
        self.assertIn('m4\t1\tm4.log', summary)
        self.assertIn('m2\t0\tm2.log', summary)
        self.assertIn('m1\t0\tm1.log', summary)

    def test_checkout_changes_warn(self):
        result, _ = self.run_case(mutate=True)
        self.assertEqual(result.returncode, 3, result.stderr)
        self.assertIn('checkout changed', result.stderr)

    def test_failure_and_checkout_change_keep_failure(self):
        result, summary = self.run_case('check-m4-production.sh', mutate=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn('checkout changed', result.stderr)
        self.assertIn('m1\t0\tm1.log', summary)

    def test_native_translation_failure_fails_m1(self):
        result, summary = self.run_case('check-native-compiler.sh')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn('m1\t1\tm1.log', summary)

    def test_boot_refinement_failure_fails_m2_and_continues(self):
        result, summary = self.run_case('check-boot-refinement.sh')
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn('m2\t1\tm2.log', summary)
        self.assertIn('m1\t0\tm1.log', summary)


if __name__ == '__main__':
    unittest.main()
