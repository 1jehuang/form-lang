"""Private mount trie: native prefix probes and repinned proof challenges."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
ROOTS = {'/dev': 2, '/dev/shm': 3, '/run': 4, '/sys': 5, '/sys/fs/cgroup': 6, '/dev/pts': 7}


class ApiZone(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def tool(self, *args):
        timeout = 600 if '--proof-frame' in args or ('--assembly' in args and '--unverified' not in args) else 30
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=timeout)

    def test_native(self):
        # Standalone userspace stimulus only. Exercise the actual owner and
        # classifier procedures with both ordinary and root archive headers.
        def proc(module, name):
            text = (HERE / module).read_text()
            start = text.index('proc ' + name)
            return text[start:text.index('\nend', start) + 4]

        source = ['''system
space archiveState 8
space header 8
machine .text
machine .globl _start
machine _start:
machine call probe
machine mov %eax, %edi
machine jmp finish
machine fk_0_fail:
machine mov $1, %edi
machine finish:
machine mov $60, %eax
machine syscall
machine ud2''']
        cases = {'', '/', '/proc', '/devil', '/runx', '/system', '/dev/PTS', '/SYS', '/sys/fs'}
        for root in ROOTS:
            cases.update((root, root + '/child', root + 'x', root[:-1], root.upper()))
        body = ['proc probe', 'local p state h x', 'state = addr archiveState', 'h = addr header',
                'store64 state h']
        for i, path in enumerate(sorted(cases)):
            # Deliberate non-NUL trailer beyond the requested prefix.
            source.append(f'string name{i} "{path}x"')
            body.append(f'p = addr name{i}')
            for tag in (0, 0x524942414d524f46):
                body.append(f'store64 h {hex(tag)}')
                for exact in (0, 1):
                    matches = [r for r in ROOTS if path == r or not exact and path.startswith(r + '/')]
                    want = ROOTS[max(matches, key=len)] if tag and matches else 0
                    body.extend((f'x = call apiZone p {len(path)} {exact}', f'if x != {want} goto bad'))
        body.extend(('return 0', 'bad:', 'return 1', 'end'))
        source.extend(('space arena 128', proc('Archive.form', 'imageOwner'), proc('Identity.form', 'imageUid'), proc('ApiMount.form', 'apiZone'), *body))
        (self.cwd / 'Probe.form').write_text('\n'.join(source) + '\n')
        for args in [(FORM, '--assembly', 'Probe.form', 'probe.s', '--unverified'),
                     ('as', '--64', 'probe.s', '-o', 'probe.o'),
                     ('ld', '-static', '-o', 'probe', 'probe.o'), ('./probe',)]:
            result = self.tool(*args)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_repinned(self):
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'ApiMount.form'
        flow = self.cwd / 'ApiMountFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, old, new in [
            ('if x != 0 goto none', 'if x != 1 goto none', 'eq uid zero (lt', 'eq uid (lit 0x1) (lt'),
            ('if n < 4', 'if n < 3', 'lt n (lit 0x4)', 'lt n (lit 0x3)'),
            ('if n < 14', 'if n < 13', 'lt n (lit 0xe)', 'lt n (lit 0xd)'),
            ('load16 path 12', 'load32 path 12', 'read16 path', 'read32 path'),
            ('return 7', 'return 2', '(lit 0x7)', '(lit 0x2)'),
            ('0x7374702f', '0x7374702e', '0x7374702f', '0x7374702e'),
            ('if x != 47 goto none\nif n < 8', 'if x != 46 goto none\nif n < 8',
             'eq b (lit 0x2f) (lt n (lit 0x8)', 'eq b (lit 0x2e) (lt n (lit 0x8)'),
        ]:
            with self.subTest(change=after):
                self.assertEqual(code.count(before), 1)
                self.assertEqual(plan.count(old), 1)
                source.write_text(code.replace(before, after))
                flow.write_text(plan.replace(old, new))
                profile.write_text(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(r'(?m)^module ApiMount [0-9a-f]{64}$',
                                         'module ApiMount ' + digest[1].decode(), original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, b'declaration ApiPriorityChecked failed type checking\n')
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
