"""Launcher policy failures must be independent of option order, without booting."""
from pathlib import Path
import subprocess
import tempfile
import unittest

import test_machine


class LaunchPolicy(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.directory = Path(scratch.name).resolve()
        self.program = [test_machine.FormKernel.artifacts / 'form-kernel']

    def refused(self, *args):
        with self.subTest(args=args):
            p = subprocess.run([*self.program, *args, '--', '/usr/bin/true'],
                               stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
            self.assertEqual((p.returncode, p.stdout, p.stderr),
                             (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n'))
            self.assertFalse(list(self.directory.iterdir()))

    def test_no_downgrade(self):
        for option in [('--tasks', '2'), ('--cpus', '2'), ('--volume', self.directory),
                       ('--allow-tcp', '127.0.0.2:8080')]:
            self.refused('--tcg', *option)
            self.refused(*option, '--tcg')
            self.refused('--kvm', *option, *option)

    def test_malformed(self):
        for tasks in ['0', '257', '0x20', '-1', '18446744073709551617']:
            self.refused('--tasks', tasks)
        self.refused('--volume', 'relative')
        for address in ['host:80', '127.0.0.1:443', '224.1.2.3:80', '::1:80', '0.0.0.0:123',
                        '127.0.0.2:0', '127.0.0.2:01', '127.0.0.2:65536', '127.0.0.2:8-9']:
            self.refused('--allow-tcp', address)
        self.refused(*(arg for n in range(9) for arg in ('--allow-tcp', f'127.0.0.2:{80+n}')))

    def test_grants_require_private_directory(self):
        private = self.directory / 'private'
        private.mkdir(mode=0o700)
        link = self.directory / 'alias'
        link.symlink_to(private, target_is_directory=True)
        public = self.directory / 'public'
        public.mkdir()
        public.chmod(0o755)
        for path in (public, link, self.directory / 'absent'):
            with self.subTest(path=path):
                p = subprocess.run([*self.program, '--volume', path, '--', '/usr/bin/true'],
                                   stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
                self.assertEqual((p.returncode, p.stdout), (126, b''), p.stderr)
        self.assertFalse(list(private.iterdir()))
        self.assertFalse(list(public.iterdir()))


if __name__ == '__main__':
    unittest.main()
