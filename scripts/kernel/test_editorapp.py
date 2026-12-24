"""Batch Vim edit and undo. Bind only TOOLS and their ELF closures."""
from pathlib import Path
import subprocess
import tempfile
import unittest


TOOLS = ('/bin/sh', '/usr/bin/vim', '/usr/bin/cat')
ENV = dict(PATH='/usr/bin:/bin', HOME='.', TMPDIR='.', LC_ALL='C', TERM='dumb',
           VIM='.', VIMRUNTIME='.')
JOB = r'''
printf 'title\nstate: draft\nend\n' > note
printf '%s\n' 'set nobackup nowritebackup noundofile nomodeline' \
    '2s/draft/approved/' 'write' 'undo' 'write restored' 'quit!' > commands
/usr/bin/vim -Nu NONE -U NONE -i NONE --noplugin -n -X -es note < commands
/usr/bin/cat note
printf 'after undo:\n'
/usr/bin/cat restored
'''
EXPECTED = '''title
state: approved
end
after undo:
title
state: draft
end
'''


class EditorApp(unittest.TestCase):
    def native(self, job=JOB):
        with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as work:
            output = subprocess.check_output(
                ['/bin/sh', '-ec', job], cwd=work, env=ENV, timeout=15,
                stdin=subprocess.DEVNULL, stderr=subprocess.STDOUT)
        self.assertEqual(output, EXPECTED.encode())
        return output.decode()

    def test_native(self):
        self.native()

    def test_bad_output(self):
        # Both saves retain the altered title despite successful undo.
        with self.assertRaises(AssertionError):
            self.native(JOB.replace('title', 'wrong'))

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
