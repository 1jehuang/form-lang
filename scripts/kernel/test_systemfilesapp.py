"""Stock systemd-tmpfiles user rules in a disposable tree."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


TOOLS = ('systemd-tmpfiles', 'mkdir', 'stat', 'readlink', 'cat', 'ls')
JOB = r'''
umask 077
mkdir "$HOME/work"
cd "$HOME/work"
conf=$HOME/work/local.conf
printf 'd %s/tree 0751 - - -\nf %s/tree/data 0640 - - - payload\nL %s/tree/ref - - - - data\nr %s/tree/* - - - -\n' \
    "$HOME/work" "$HOME/work" "$HOME/work" "$HOME/work" > "$conf"
systemd-tmpfiles --user --create "$conf"
ls -A1 tree
stat -c '%n %F %a' tree tree/data tree/ref
readlink tree/ref
cat tree/ref
printf '\n'
systemd-tmpfiles --user --remove "$conf"
stat -c '%n %F %a' tree
ls -A1 tree
ls -A1 .
'''
EXPECTED = '''data
ref
tree directory 751
tree/data regular file 640
tree/ref symbolic link 777
data
payload
tree directory 751
local.conf
tree
'''


def environment(home):
    return dict(PATH='/usr/bin', LC_ALL='C', HOME=home, TMPDIR=home,
                XDG_RUNTIME_DIR=home, SYSTEMD_LOG_TARGET='console')


class SystemFilesApp(unittest.TestCase):
    def native(self, job=JOB):
        self.assertNotEqual(os.geteuid(), 0, 'run native test unprivileged')
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as work:
            # No specifiers, globs, escapes or field separators in tmpfiles paths.
            self.assertRegex(work, r'\A/[a-zA-Z0-9_./-]+\Z')
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job], cwd=work, env=environment(work),
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, timeout=20, text=True)
        self.assertEqual(output, EXPECTED)
        return output

    def test_native(self):
        self.native()

    def test_bad_output(self):
        for old, new in [('0640', '0600'), ('payload', 'changed'), ('--remove', '--create')]:
            with self.subTest(change=new), self.assertRaises(AssertionError):
                self.native(JOB.replace(old, new))

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                # Bind needs the stock private RUNPATH before any --elf records.
                app.args.extend(['--dir', '/usr/lib/systemd', '/usr/lib/systemd'])
                app.elf('/bin/sh')
                for tool in TOOLS:
                    app.elf('/usr/bin/' + tool)
                job = 'umask 077\nmkdir /tmp/systemfilesapp\n' + JOB
                self.assertEqual(app.launch('/bin/sh', '-ec', job,
                                            **environment('/tmp/systemfilesapp')), expected)


if __name__ == '__main__':
    unittest.main()
