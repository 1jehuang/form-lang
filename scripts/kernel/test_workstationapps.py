"""Unmodified diff, patch, rsync and FFmpeg with locally generated inputs.

No files in the native scratch directory are passed to the VM.
Run WorkstationApps.test_native and .test_bad_output without a kernel.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ENV = dict(PATH='/usr/bin:/bin', LC_ALL='C', TMPDIR='.', HOME='.')
JOB = r'''
printf 'begin\nold\nend\n' > original
printf 'begin\nnew\nextra\nend\n' > revised
status=0
diff -u --label original --label revised original revised > change || status=$?
test "$status" = 1
while IFS= read -r line; do printf '%s\n' "$line"; done < change
patch -sf -F0 original < change
cmp original revised
printf 'applied\n'
patch -sfR -F0 original < change
while IFS= read -r line; do printf '%s\n' "$line"; done < original
status=0
cmp -s original revised || status=$?
test "$status" = 1
printf 'reversed\n'
'''
EXPECTED = '''--- original
+++ revised
@@ -1,3 +1,4 @@
 begin
-old
+new
+extra
 end
applied
begin
old
end
reversed
'''


class WorkstationApps(unittest.TestCase):
    def native(self, job=JOB):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as work:
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job], cwd=work, env=ENV, timeout=15,
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(output, EXPECTED)
        return output

    def test_native(self):
        self.native()

    def test_bad_output(self):
        # Both tools still agree, but the source edit is not the one requested.
        with self.assertRaises(AssertionError):
            self.native(JOB.replace('extra', 'wrong'))

    def test_guest(self):
        import test_machine
        expected = test_machine.FormKernel.banner.decode() + self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                for tool in ('/bin/sh', '/usr/bin/diff', '/usr/bin/patch', '/usr/bin/cmp'):
                    app.elf(tool)
                self.assertEqual(app.launch('/bin/sh', '-ec', 'cd /tmp\n' + JOB, **ENV), expected)


class StockTools(unittest.TestCase):
    """Compare actual file aliases and binary output, not just process exit."""
    def compare(self, argv, bindings):
        import test_machine
        kernel = test_machine.FormKernel.artifacts / 'form-kernel'
        env = {'LC_ALL': 'C', 'PATH': '/usr/bin:/bin'}
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            def capture(args):
                result = subprocess.run(args, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=120)
                self.assertEqual((result.returncode, result.stderr), (0, b''))
                return result.stdout

            expected = capture(argv)
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend):
                    actual = capture([kernel, backend, '--memory', '1024', '--wall-ms', '80000',
                                      '--env', 'LC_ALL=C', '--env', 'PATH=/usr/bin:/bin',
                                      *bindings, '--', *argv])
                    self.assertEqual(actual, expected)
            return expected

    def test_rsync(self):
        # No remote peer or host path: each run creates the tree from scratch.
        job = r'''
umask 022
mkdir src dst
printf 'first\n' >src/data
printf 'remove\n' >dst/extra
ln -s data src/link
ln src/data src/second
rsync -aHXc --delete src/ dst/
test ! -e dst/extra
test -L dst/link
test dst/data -ef dst/second
cat dst/link
printf 'second\n' >src/data
rsync -aHXc --delete src/ dst/
test dst/data -ef dst/second
cat dst/second
'''
        bindings = []
        for name in ('rsync', 'mkdir', 'ln', 'cat'):
            path = '/usr/bin/' + name
            bindings.extend(['--elf', path, path])
        output = self.compare(['/bin/sh', '-ec', job], bindings)
        self.assertEqual(output, b'first\nsecond\n')

    def test_archival_aliases(self):
        # An alias shares the link inode, not the object selected by its
        # relative text. cp and tar must each build their own pair; exchanging
        # one parent from each copy must leave the split pairs intact.
        job = r'''
umask 022
mkdir stage stage/a stage/b unpack
printf 'alpha\n' >stage/a/payload
printf 'beta\n' >stage/b/payload
ln -s payload stage/a/ref
ln -P stage/a/ref stage/b/ref
identity() { stat -c '%d:%i' "$1/ref"; }
report() {
    test -L "$1/ref"
    test -L "$2/ref"
    test "$(identity "$1")" = "$(identity "$2")"
    test "$(stat -c %h "$1/ref")" = 2
    cat "$1/ref" "$2/ref"
}
cp -a stage saved
tar -cf bundle.tar stage
tar -xf bundle.tar -C unpack
test "$(identity stage/a)" != "$(identity saved/a)"
test "$(identity stage/a)" != "$(identity unpack/stage/a)"
report stage/a stage/b
report saved/a saved/b
report unpack/stage/a unpack/stage/b
mv -T --exchange --no-copy saved/a unpack/stage/b
report unpack/stage/b saved/b
report unpack/stage/a saved/a
'''
        bindings = []
        for name in ('mkdir', 'ln', 'stat', 'cat', 'cp', 'tar', 'mv'):
            path = '/usr/bin/' + name
            bindings.extend(['--elf', path, path])
        output = self.compare(['/bin/sh', '-ec', job], bindings)
        self.assertEqual(output, b'alpha\nbeta\n' * 5)

    def test_ffmpeg(self):
        # Installed FFmpeg can depend on libpulsecommon outside /usr/lib.
        # Generate a test pattern in memory; no host media or device access.
        pulse = '/usr/lib/pulseaudio'
        bindings = ['--dir', pulse, pulse] if Path(pulse).is_dir() else []
        pixels = self.compare(['/usr/bin/ffmpeg', '-hide_banner', '-nostdin',
                               '-loglevel', 'error', '-threads', '1', '-f', 'lavfi',
                               '-i', 'testsrc=size=16x16:rate=1', '-frames:v', '1',
                               '-threads', '1', '-f', 'rawvideo', '-pix_fmt', 'rgb24',
                               'pipe:1'], bindings)
        self.assertEqual(len(pixels), 16 * 16 * 3)
        self.assertGreater(len(set(pixels)), 6)


if __name__ == '__main__':
    unittest.main()
