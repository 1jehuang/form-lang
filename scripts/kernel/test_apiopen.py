"""Read-only mount creation precedence and fdOpen proof controls."""
import errno
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'


class ApiOpen(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def check_missing(self, path):
        with self.assertRaises(OSError) as failure:
            os.open(path, os.O_RDONLY)
        self.assertEqual(failure.exception.errno, errno.ENOENT)

    def test_native(self):
        path = self.cwd / 'new'
        self.check_missing(path)
        flags = os.O_CREAT | os.O_EXCL | os.O_WRONLY
        os.close(os.open(path, flags, 0o600))
        with self.assertRaises(FileExistsError):
            os.open(path, flags, 0o600)

    def test_native_readonly(self):
        # Test a private read-only tree, independent of the host /sys flags.
        script = '''
import errno, os
for flags in (os.O_RDONLY, os.O_WRONLY | os.O_EXCL):
    try:
        os.open('/sys/new', flags | os.O_CREAT, 0o600)
    except OSError as exc:
        if exc.errno != errno.EROFS:
            raise
    else:
        raise AssertionError('created on a read-only mount')
    if os.path.exists('/sys/new'):
        raise AssertionError('creation leaked')
'''
        self.run_tool('bwrap', '--unshare-all', '--die-with-parent', '--new-session',
                      '--clearenv', '--ro-bind', '/usr', '/usr', '--symlink', 'usr/lib', '/lib64',
                      '--symlink', 'usr/lib', '/lib', '--ro-bind', self.cwd, '/sys',
                      '--chdir', '/', '/usr/bin/python3', '-I', '-B', '-S', '-c', script)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Open.form'
        flow = self.cwd / 'OpenFlow.form'
        plan = flow.read_text()
        code = source.read_text()
        command = (FORM, '--proof-frame', source.name, frame)
        self.run_tool(*command)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('call apiSide canon', 'call apiSide mode', 'side canon', 'side mode'),
            ('if check == 5 goto ro', 'if check == 6 goto ro',
             'eq zone (lit 0x5)', 'eq zone (lit 0x6)'),
            ('if check == 5 goto ro', 'if check == 5 goto denied',
             'eq zone (lit 0x5) (ret (wrap z (lit 0x1e)',
             'eq zone (lit 0x5) (ret (wrap z (lit 0xd)'),
            ('call fsCreate canon mode', 'call fsCreate mode mode',
             'create canon', 'create mode'),
        ]
        for old, new, before, after in cases:
            with self.subTest(mutation=new):
                self.assertEqual(code.count(old), 1)
                self.assertEqual(plan.count(before), 1)
                source.write_text(code.replace(old, new))
                flow.write_text(plan.replace(before, after))
                profile.write_bytes(original)
                stale = self.run_tool(*command, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Open [0-9a-f]{64}$',
                                         b'module Open ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = self.run_tool(*command, check=False)
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, b'declaration ApiOpenChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
