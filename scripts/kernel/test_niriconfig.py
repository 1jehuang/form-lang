"""Offline niri KDL validation only, never start the compositor."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest


GOOD = 'output "DP-1" { scale 2; }\nbinds { Mod+Q { close-window; }; }\n'
FILES = {'good.kdl': GOOD, 'bad.kdl': GOOD.replace('close-window', 'bogus-action')}
ENV = dict(LC_ALL='C', NO_COLOR='1', RUST_LOG='info')
JOB = '''
/usr/bin/niri validate -c good.kdl
if /usr/bin/niri validate -c bad.kdl; then exit 2; else status=$?; fi
test "$status" = 1
printf 'bad.kdl exit %s\\n' "$status"
'''


class NiriConfig(unittest.TestCase):
    def fixtures(self, root):
        for name, text in FILES.items():
            (root / name).write_text(text)

    def transcript(self, output):
        stamp = re.match(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{6}Z', output)
        self.assertIsNotNone(stamp, output)
        body = output[stamp.end():]
        self.assertTrue(body.startswith('  INFO niri: config is valid\nError:   × error loading config\n'), body)
        self.assertIn('error parsing KDL', body)
        self.assertIn('[bad.kdl:1:1]', body)
        self.assertIn('2 │ ' + FILES['bad.kdl'].splitlines()[1], body)
        self.assertIn('invalid value', body)
        self.assertTrue(body.endswith('\nbad.kdl exit 1\n'), body)
        return body

    def native(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / 'home').mkdir()
            self.fixtures(root)
            cpu = min(os.sched_getaffinity(0))
            return subprocess.check_output(
                ['/usr/bin/taskset', '-c', str(cpu), '/bin/sh', '-ec', JOB],
                cwd=root, env=dict(ENV, HOME=str(root / 'home'), TMPDIR=work),
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, text=True, timeout=15)

    def test_native(self):
        self.transcript(self.native())

    def compare(self, actual, expected):
        self.assertEqual(self.transcript(actual), expected)

    def test_mismatch(self):
        output = self.native()
        expected = self.transcript(output)
        self.assertIn('DP-1', output)
        with self.assertRaises(AssertionError):
            self.compare(output.replace('DP-1', 'DP-2'), expected)

    def test_guest(self):
        import test_machine
        expected = self.transcript(self.native())
        banner = test_machine.FormKernel.banner.decode()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1] = backend
                app.elf('/bin/sh')
                app.elf('/usr/bin/niri')
                self.fixtures(app.cwd)
                for name in FILES:
                    app.data('/tmp/' + name, app.cwd / name)
                output = app.launch('/bin/sh', '-ec', 'cd /tmp\n' + JOB,
                                    HOME='/tmp/home', TMPDIR='/tmp', **ENV)
                self.assertTrue(output.startswith(banner), output)
                self.compare(output[len(banner):], expected)


if __name__ == '__main__':
    unittest.main()
