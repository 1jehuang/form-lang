"""Repin matching mutations in a private copy, never the reviewed inputs."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


import test_machine

HERE = Path(__file__).resolve().parent
FORM = Path(os.environ.get('FORM', HERE.parents[1] / 'form')).resolve()


class TrapBarrier(unittest.TestCase):
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_matching_mutations(self):
        cases = (
            ('TrapBarrier', 'if log == 0 goto syscall', 'if log == 2 goto syscall',
             'eq logging z (jcall', 'eq logging (lit 0x2) (jcall'),
            ('TrapBarrier', 'failed:\ncall twinJoin', 'failed:\ncall twinStart',
             'let failed := join', 'let failed := start'),
            ('TrapBarrier', 'tick:\ncall twinJoin', 'tick:\ncall twinStart',
             'let tick := join', 'let tick := start'),
            ('TrapLaunch', 'if result != 0 goto switch\nlaunch:',
             'if result == 0 goto switch\nlaunch:',
             '(start (fun (started : V) => ret (lit 0x0))) (jswitch frame))',
             '(jswitch frame) (start (fun (started : V) => ret (lit 0x0))))'),
            ('TrapDualMode', 'trace = trace | 2', 'trace = trace | 0',
             'bor log (lit 0x2)', 'bor log (lit 0x0)'),
        )
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self.cwd = Path(tmp)
            baseline = self._valid_frame('Supervisor')
            for law, old, new, plan, replacement in cases:
                with self.subTest(mutation=new):
                    for name, before, after in [('Supervisor', old, new),
                                                ('TrapFlow', plan, replacement)]:
                        path = self.cwd / (name + '.form')
                        source = (HERE / path.name).read_text()
                        self.assertEqual(source.count(before), 1)
                        path.write_text(source.replace(before, after))
                    shutil.copyfile(HERE / 'Architecture.form', self.cwd / 'Architecture.form')
                    # The preexisting timer law sees this mutation first. Require
                    # the independent barrier law to reject the same change too.
                    if old.startswith('tick:'):
                        self._assert_repinned_rejected(baseline, b'TrapRouteChecked')
                        p = subprocess.run([FORM, '--check', 'TrapBarrier.form'], cwd=self.cwd,
                                           capture_output=True, timeout=30)
                        self.assertEqual(p.returncode, 1)
                        self.assertEqual(p.stderr, b'declaration TrapBarrierChecked failed type checking\n')
                    else:
                        self._assert_repinned_rejected(baseline, (law + 'Checked').encode())


if __name__ == '__main__':
    unittest.main()
