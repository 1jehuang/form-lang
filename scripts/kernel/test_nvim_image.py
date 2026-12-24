"""Compare stock headless Neovim editing on Linux and the guest."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import ENV, KERNEL, archive, base_tree

SOURCE = b'local answer = 41\nreturn answer\n'
EXPECTED = b'local answer = 42\nreturn answer\n'
LUA = r'''local api = vim.api
vim.cmd('silent edit answer.lua')
api.nvim_buf_set_text(0, 0, 15, 0, 17, {'42'})
vim.cmd('silent write')
vim.cmd('bwipeout')
vim.cmd('silent edit answer.lua')
local text = table.concat(api.nvim_buf_get_lines(0, 0, -1, true), '\n') .. '\n'
local child = vim.system({'/usr/bin/cat', 'answer.lua'}):wait(5000)
assert(child.code == 0 and child.signal == 0 and child.stderr == '')
assert(child.stdout == text)
local expected = assert(io.open('expected', 'rb'))
assert(text == expected:read('*a'), 'saved bytes mismatch')
expected:close()
io.stdout:write(child.stdout)
'''
JOB = '''cd "$1"
export HOME="$PWD" TMPDIR="$PWD" VIMRUNTIME="$PWD/runtime" LC_ALL=C PATH=/usr/bin
# Image files are immutable. Start the editor on a fresh writable copy.
/usr/bin/cat source.lua >answer.lua
exec /usr/bin/nvim -u NONE -i NONE -n --headless -l edit.lua
'''


def stage(directory, expected):
    (directory / 'runtime').mkdir()
    (directory / 'source.lua').write_bytes(SOURCE)
    (directory / 'expected').write_bytes(expected)
    (directory / 'edit.lua').write_text(LUA)


def run_job(work, prefix, directory):
    return subprocess.run([*prefix, '/usr/bin/bash', '-ec', JOB, 'editor', directory],
                          cwd=work, env=ENV, input=b'', capture_output=True, timeout=60)


class NvimImage(unittest.TestCase):
    def control(self, work):
        for name, expected in [('stale', SOURCE), ('good', EXPECTED)]:
            directory = work / name
            directory.mkdir()
            stage(directory, expected)
            p = run_job(directory, [], directory)
            self.assertEqual((directory / 'answer.lua').read_bytes(), EXPECTED, p.stderr)
            if name == 'stale':
                self.assertNotEqual(p.returncode, 0)
                self.assertIn(b'saved bytes mismatch', p.stderr)
                self.assertEqual(p.stdout, b'')
            else:
                self.assertEqual((p.returncode, p.stderr, p.stdout), (0, b'', EXPECTED))
                return p.stdout

    def test_edit(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp).resolve()
            expected = self.control(work)
            root = work / 'root'
            root.mkdir()
            base_tree(root, ('bash', 'nvim', 'cat'))
            stage(root / 'tmp', EXPECTED)
            image = work / 'editor.cpio'
            archive(root, image)
            p = run_job(work, [KERNEL, '--kvm', '--memory', '512', '--wall-ms', '30000',
                               '--initramfs', image, '--'], '/tmp')
            self.assertEqual((p.returncode, p.stderr, p.stdout), (0, b'', expected))


if __name__ == '__main__':
    unittest.main()
