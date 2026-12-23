"""Source edit round trip with /bin/sh, GNU diffutils and GNU patch.

Only host ELF tools and their loader/library closures are bound. The shell
creates every input in an empty native directory or the guest's private /tmp.
Run WorkstationApps.test_native and .test_bad_output without a kernel.
"""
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


if __name__ == '__main__':
    unittest.main()
