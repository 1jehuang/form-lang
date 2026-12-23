"""Read-only stock findmnt comparison. Requires util-linux with listmount."""
import subprocess
import unittest


FINDMNT = '/usr/bin/findmnt'
COLUMNS = 'TARGET,SOURCE,FSTYPE,FSROOT,MAJ:MIN,ID,PARENT,PROPAGATION,VFS-OPTIONS'
ENV = {'PATH': '/usr/bin:/bin', 'LANG': 'C', 'HOME': '/tmp'}


def query(method):
    # Leave mountinfo implicit to test the default libmount path.
    args = [FINDMNT, '-n', '-r', '-o', COLUMNS]
    if method == 'listmount':
        args[-1] += ',UNIQ-ID'
        args.append('--kernel=listmount')
    return args


class MountApps(unittest.TestCase):
    def root(self, output, method):
        roots = [line.split() for line in output.splitlines() if line.startswith('/ ')]
        self.assertEqual(len(roots), 1, roots)
        row = roots[0]
        self.assertEqual(len(row), 10 if method == 'listmount' else 9)
        self.assertTrue(row[3].startswith('/'))
        self.assertRegex(row[4], r'^\d+:\d+$')
        self.assertGreater(int(row[5]), 0)
        self.assertGreater(int(row[6]), 0)
        self.assertIn(row[8].split(',')[0], ('rw', 'ro'))
        if method == 'listmount':
            self.assertGreater(int(row[9]), 0)
        return row[:9]

    def native(self):
        roots = []
        for method in ('mountinfo', 'listmount'):
            result = subprocess.run(query(method), env=ENV, capture_output=True,
                                    text=True, timeout=15, check=True)
            self.assertEqual(result.stderr, '')
            roots.append(self.root(result.stdout, method))
        # Linux may use a subvolume, a different parent, and many other mounts.
        self.assertEqual(*roots)

    def test_native(self):
        self.native()

    def test_native_no_match(self):
        for method in ('mountinfo', 'listmount'):
            with self.subTest(method=method):
                # A mountpoint is not the same as the filesystem containing it.
                result = subprocess.run([*query(method), '--mountpoint', '/proc/self/mountinfo'],
                                        env=ENV, capture_output=True, text=True, timeout=15)
                self.assertEqual((result.returncode, result.stdout, result.stderr), (1, '', ''))

    def test_guest(self):
        import test_machine
        self.native()
        banner = test_machine.FormKernel.banner.decode()
        for backend in ('--kvm', '--tcg'):
            app = test_machine.FormApplications()
            self.addCleanup(app.doCleanups)
            app.setUp()
            app.args[1:] = [backend, '--report', '--memory', '512']
            app.elf(FINDMNT)
            for method in ('mountinfo', 'listmount'):
                with self.subTest(backend=backend, method=method):
                    out = app.launch(*query(method))
                    self.root(out.removeprefix(banner), method)
                    # Exact full enumeration excludes /persist and any synthetic mounts.
                    suffix = ' 2147483649' if method == 'listmount' else ''
                    child = ' 2147483650' if method == 'listmount' else ''
                    self.assertEqual(out, banner + '/ tmpfs tmpfs / 0:1 1 1 private rw,noatime' + suffix + '\n'
                                     + '/proc proc proc / 0:2 2 1 private ro,nosuid,nodev,noexec,noatime' + child + '\n')


if __name__ == '__main__':
    unittest.main()
