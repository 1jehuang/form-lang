"""Timestamp admission checks and a native/guest Linux ABI regression."""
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
KERNEL = ROOT / '.lake/serverless/form-kernel'


class FileTimes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def run_tool(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 45
        return subprocess.run(args, cwd=self.cwd, capture_output=True, check=check, timeout=timeout)

    def test_linux_reference(self):
        self.run_tool(KERNEL.with_name('TimeStampProbe'))

    def test_archive_restore(self):
        fixture = KERNEL.with_name('TimeStampProbe')
        result = self.run_tool(KERNEL, '--tcg', '--report', '--memory', '128',
                               '--file', '/fixture', fixture, '--', '/fixture', 'image', check=False)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_real_archive_tools(self):
        """Exercise named outputs, not the easier gzip -c or tar -O path."""
        original = (HERE / 'TimeStampProbe.form').read_bytes()
        env = {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C'}
        tools = ['sh', 'tar', 'gzip', 'touch', 'stat', 'cat']
        bind = [arg for tool in tools for arg in ('--elf', '/usr/bin/'+tool, '/usr/bin/'+tool)]
        for name, command in [('gzip', 'gzip sample; gzip -d sample'),
                              ('tar', 'tar -cf out.tar sample; tar -xf out.tar')]:
            with self.subTest(tool=name):
                script = ('cat > sample; touch -d @1700000001 sample; ' + command +
                          '; stat -c %Y sample; cat sample')
                job = ['/usr/bin/sh', '-ec', script]
                def run(argv):
                    p = subprocess.run(argv, cwd=self.cwd, env=env, input=original,
                                       capture_output=True, timeout=30)
                    self.assertEqual((p.returncode, p.stderr), (0, b''), p)
                    return p.stdout
                oracle = run(job)
                self.assertEqual(oracle, b'1700000001\n'+original)
                self.assertEqual(run([KERNEL, '--kvm', '--stdin', *bind, '--', *job]), oracle)

    def test_repinned_timestamp_mutations(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'
        source = self.cwd / 'Stat.form'
        code = source.read_bytes()

        def check():
            return self.run_tool(FORM, '--proof-frame', 'Stat.form', frame, check=False)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = [
            ('statCall', b'allowed = 0x1100', b'allowed = 0x1000'),
            ('stampValid', b'ns < 1000000000', b'ns < 1000000001'),
            ('stampPut', b'ns == 1073741822 goto done', b'ns == 1073741821 goto done'),
            ('stampSet', b'd = d * 1000', b'd = d * 100'),
            ('stampSet_commit', b'store64 node p 48', b'store64 node p 56'),
            ('stampRead', b'store32 dst d 120', b'store32 dst d 124'),
            ('stampRead', b'store64 dst c 88', b'store64 dst c 80'),
        ]
        for segment, before, after in cases:
            with self.subTest(segment=segment, mutation=after):
                self.assertEqual(code.count(before), 1)
                source.write_bytes(code.replace(before, after))
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Stat [0-9a-f]{64}$',
                                         b'module Stat ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration ArchFlow_{segment} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
