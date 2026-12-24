"""Offline systemd unit verification, never start or install any units."""
from pathlib import Path
import subprocess
import tempfile
import unittest


TOOLS = ('/bin/sh', '/usr/bin/systemd-analyze', '/usr/bin/true')
ENV = dict(PATH='/usr/bin', LC_ALL='C', SYSTEMD_COLORS='0', SYSTEMD_LOG_TARGET='console')
HEADER = '[Unit]\nDefaultDependencies=no\n[Service]\nType=simple\n'
START = 'ExecStart=/usr/bin/true\n'
UNITS = {'single.service': START, 'missing.service': 'RemainAfterExit=yes\n',
         'double.service': START * 2}
# Preserve each child's exit status in the transcript, including expected failures.
JOB = '''
for unit in single.service missing.service double.service; do
    rc=0
    /usr/bin/systemd-analyze verify --man=no --generators=no --recursive-errors=no "$SYSTEMD_UNIT_PATH/$unit" 2>&1 || rc=$?
    echo "$unit status=$rc"
done
'''
EXPECTED = '''single.service status=0
missing.service: Service has no ExecStart=, ExecStop=, or SuccessAction=. Refusing.
Unit missing.service has a bad unit file setting.
missing.service status=1
double.service: Service has more than one ExecStart= setting, which is only allowed for Type=oneshot services. Refusing.
Unit double.service has a bad unit file setting.
double.service status=1
'''


class SystemUnitsApp(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name, body in UNITS.items():
            (self.root / name).write_text(HEADER + body)

    def native(self):
        output = subprocess.check_output(
            ['/bin/sh', '-ec', JOB], cwd=self.root, text=True, timeout=15,
            stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT,
            env=dict(ENV, SYSTEMD_UNIT_PATH=str(self.root), TMPDIR=str(self.root)))
        self.assertEqual(output, EXPECTED)
        return output

    def test_native(self):
        self.native()

    def test_wrong_diagnosis(self):
        # Both bad units still fail with status 1 after this substitution.
        (self.root / 'missing.service').write_text(HEADER + START * 2)
        with self.assertRaises(AssertionError):
            self.native()

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.args.extend(['--dir', '/usr/lib/systemd', '/usr/lib/systemd'])
                for tool in TOOLS:
                    app.elf(tool)
                for name in UNITS:
                    app.data('/inputs/' + name, self.root / name)
                # Supply a private runtime hierarchy, never the host's /run.
                app.elf('/usr/bin/mkdir')
                app.elf('/usr/bin/cat')
                # Boot inputs can be executed. Create ordinary non-executable
                # unit files with the same contents and mode as on Linux.
                setup = '''
mkdir -p /run /tmp/units
umask 022
for file in /inputs/*.service; do cat "$file" > "/tmp/units/${file##*/}"; done
'''
                output = app.launch('/bin/sh', '-ec', setup + JOB, **ENV,
                                    SYSTEMD_UNIT_PATH='/tmp/units', TMPDIR='/tmp')
                self.assertEqual(output, expected)


if __name__ == '__main__':
    unittest.main()
