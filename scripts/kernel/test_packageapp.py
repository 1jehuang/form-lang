"""Compare stock pacman offline queries against a private local database."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ENV = dict(PATH='/usr/bin', LC_ALL='C', HOME='.', TMPDIR='.')
JOB = r"""
umask 077
mkdir packageapp
cd packageapp
mkdir keys db db/local db/local/form-tools-2.3-4 db/local/form-base-1.0-2
printf '9\n' > db/local/ALPM_DB_VERSION
printf '[options]\nDBPath = %s/db\nLogFile = %s/log\nGPGDir = %s/keys\n' "$PWD" "$PWD" "$PWD" > pacman.conf
printf '%%NAME%%\nform-tools\n\n%%VERSION%%\n2.3-4\n\n' > db/local/form-tools-2.3-4/desc
printf '%%FILES%%\nusr/bin/form-tool\nusr/share/form/User Guide.txt\n\n' > db/local/form-tools-2.3-4/files
printf '%%NAME%%\nform-base\n\n%%VERSION%%\n1.0-2\n\n' > db/local/form-base-1.0-2/desc
pacman --config ./pacman.conf -Q
pacman --config ./pacman.conf -Ql form-tools
if pacman --config ./pacman.conf -Q form-absent 2>&1; then exit 2; else test "$?" = 1; fi
"""
EXPECTED = """form-base 1.0-2
form-tools 2.3-4
form-tools /usr/bin/form-tool
form-tools /usr/share/form/User Guide.txt
error: package 'form-absent' was not found
"""


class PackageApp(unittest.TestCase):
    def native(self, job=JOB):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as work:
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job], cwd=work, env=ENV, timeout=20,
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(output, EXPECTED)
        return output

    def test_native(self):
        self.native()

    def test_bad_output(self):
        for old, new in [('User Guide.txt', 'Wrong.txt'), ('1.0-2', '1.0-3'),
                         ('form-base', 'form-other')]:
            with self.subTest(change=new), self.assertRaises(AssertionError):
                self.native(JOB.replace(old, new))

    def test_missing_record(self):
        job = '\n'.join(line.replace(' db/local/form-base-1.0-2', '')
                        for line in JOB.splitlines() if 'form-base-1.0-2/desc' not in line)
        with self.assertRaises(AssertionError):
            self.native(job)

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/bin/sh')
                for tool in ('mkdir', 'pacman'):
                    app.elf('/usr/bin/' + tool)
                self.assertEqual(app.launch('/bin/sh', '-ec', 'cd /tmp\n' + JOB, **ENV), expected)


if __name__ == '__main__':
    unittest.main()
