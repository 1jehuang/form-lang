"""Round-trip a synthetic tree with stock GNU tar, gzip and /bin/sh."""
from pathlib import Path
import subprocess
import tempfile
import unittest


ENV = dict(PATH='/usr/bin', LC_ALL='C', HOME='.', TMPDIR='.')
TOOLS = ('mkdir', 'chmod', 'ln', 'mkfifo', 'tar', 'gzip', 'stat', 'readlink', 'cat')
JOB = r'''
umask 077
mkdir archiveapp
cd archiveapp
mkdir tree restored
printf 'alpha\nbeta\n' > tree/data
ln tree/data tree/alias
ln -s data tree/ref
mkfifo tree/channel
chmod 751 tree
chmod 640 tree/data
chmod 620 tree/channel
tar --format=ustar --numeric-owner -cf bundle.tar tree
gzip -n -c bundle.tar > bundle.gz
gzip -t bundle.gz
gzip -dc bundle.gz > unpack.tar
tar --no-same-owner -xpf unpack.tar -C restored
cd restored/tree
test -f data
test -f alias
test -L ref
test -p channel
test data -ef alias
stat -c '%n %F %a' . data alias channel
stat -c 'links %h' data
readlink ref
cat data
printf 'gamma\n' >> alias
cat ref
'''
EXPECTED = '''. directory 751
data regular file 640
alias regular file 640
channel fifo 620
links 2
data
alpha
beta
alpha
beta
gamma
'''


class ArchiveApp(unittest.TestCase):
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
        # Successful archive round trips must still match the independent oracle.
        for old, new in (('alpha', 'wrong'), ('751', '750'), ('-s data', '-s alias')):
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
                app.elf('/bin/sh')
                for tool in TOOLS:
                    app.elf('/usr/bin/' + tool)
                self.assertEqual(app.launch('/bin/sh', '-ec', 'cd /tmp\n' + JOB, **ENV), expected)


if __name__ == '__main__':
    unittest.main()
