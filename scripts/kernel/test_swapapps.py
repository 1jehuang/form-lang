"""Exchange two populated deployment trees, then roll back without copying."""
import os
import subprocess
import tempfile
import unittest


ENV = dict(PATH='/usr/bin:/bin', LC_ALL='C', TMPDIR='.', HOME='.')
TOOLS = ('/bin/sh', '/usr/bin/mkdir', '/usr/bin/stat', '/usr/bin/mv', '/usr/bin/exch')
JOB = r'''
/usr/bin/mkdir live backup
printf 'stable\n' >live/version
printf 'candidate\n' >backup/version
exec 3<live/version 4<backup/version
identity() {
    /usr/bin/stat -c '%d:%i' "$1" "$1/version"
}
report() {
    read -r active <live/version
    read -r spare <backup/version
    printf '%s live=%s backup=%s\n' "$1" "$active" "$spare"
}
old=$(identity live)
new=$(identity backup)
test "$old" != "$new"
/usr/bin/mv -T --exchange --no-copy live backup
test "$(identity live)" = "$new"
test "$(identity backup)" = "$old"
report deployed
read -r first <&3
read -r second <&4
printf 'retained %s %s\n' "$first" "$second"
/usr/bin/exch live backup
test "$(identity live)" = "$old"
test "$(identity backup)" = "$new"
report restored
'''
EXPECTED = '''deployed live=candidate backup=stable
retained stable candidate
restored live=stable backup=candidate
'''


class SwapApps(unittest.TestCase):
    def native(self, job=JOB):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job], cwd=work, env=ENV, timeout=15,
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(output, EXPECTED)
        return output

    def test_native(self):
        self.native()

    def test_bad_output(self):
        # Reopening live by name after deployment loses the old descriptor's view.
        with self.assertRaises(AssertionError):
            self.native(JOB.replace('first <&3', 'first <live/version'))

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                for tool in TOOLS:
                    app.elf(tool)
                self.assertEqual(app.launch('/bin/sh', '-ec', 'cd /tmp\n' + JOB, **ENV), expected)


if __name__ == '__main__':
    unittest.main()
