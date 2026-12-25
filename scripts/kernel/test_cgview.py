"""Guest cgroup snapshot ABI and repinned CPS challenges, no guest required."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
HOST = '''system
space hdr 32
space arena 136
space emitted 131074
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
machine ud2
machine fk_3_kCopy:
machine mov %rdx, %rcx
machine rep movsb
machine xor %eax, %eax
machine ret
machine fk_2_dump:
machine mov %rsi, %rdx
machine mov %rdi, %rsi
machine mov $1, %edi
machine mov $1, %eax
machine syscall
machine ret
'''


class GroupView(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def tool(self, *args):
        timeout = 600 if '--proof-frame' in args else 30
        return subprocess.run(args, cwd=self.cwd, capture_output=True, timeout=timeout)

    def test_native(self):
        # Real emission, namespace predicates and leader resolution over sparse slots.
        def body(module):
            return (HERE / (module + '.form')).read_text().split('system implements Architecture')[1]

        def proc(module, name):
            text = body(module)
            start = text.index('proc ' + name + '\n') if name in ('imageOwner', 'imageUid') else text.index('proc ' + name + ' ')
            return text[start:text.index('\nend', start) + 4]

        source = [HOST, body('ProcEmit'), body('GroupView'), proc('Archive', 'imageOwner'),
                  proc('Identity', 'imageUid'),
                  proc('ApiMount', 'apiZone'), proc('ApiMount', 'apiSide'), proc('Names', 'nsLen'),
                  proc('Names', 'nsInside'), proc('GroupTask', 'cgHome'), proc('GroupTask', 'cgLive'),
                  proc('GroupTask', 'cgResolve'), proc('GroupTask', 'cgLeader'), '''
space archiveState 8
space header 8
space rows 2048
space current 8
space init 1504
space child 1504
space dead 1504
space thread 1504
space parent 8
space leaf 8
space near 8
string parentName "/sys/fs/cgroup/a"
string leafName "/sys/fs/cgroup/a/b"
string nearName "/sys/fs/cgroup/ab"
string notGroup "/sys/fs/cgroupx/a"
string mountName "/sys/fs/cgroup"
proc taskAt i
local p n
if i >= 256 goto absent
p = addr rows
n = i * 8
p = p + n
p = load64 p
return p
absent:
return 0
end
proc taskSelf
local p
p = addr current
p = load64 p
return p
end
proc probe
local h b a l n p r t len
h = addr hdr
b = addr emitted
store64 h b
p = addr archiveState
t = addr header
store64 p t
store64 t 0x524942414d524f46
a = addr parent
l = addr leaf
n = addr near
p = addr parentName
store64 a p
p = addr leafName
store64 l p
p = addr nearName
store64 n p
r = call cgBusy 0
if r != 0 goto bad
p = addr rows
t = addr init
store64 p t
store64 t 1
store64 t 1 8
store64 t t 16
t = addr dead
store64 p t 8
store64 t 4
store64 t 9 8
store64 t t 16
store64 t a 1496
t = addr thread
store64 p t 16
store64 t 1
store64 t 10 8
r = addr init
store64 t r 16
store64 t a 1496
t = addr child
store64 p t 2040
store64 t 5
store64 t 12345 8
store64 t t 16
store64 t l 1496
p = addr current
store64 p t
r = call cgBusy 0
if r != 1 goto bad
r = call cgBusy l
if r != 1 goto bad
r = call cgBusy a
if r != 1 goto bad
r = call cgBusy n
if r != 0 goto bad''']
        expected = bytearray()

        def view(tag, key, data, used=0):
            source.extend((f'store64 h {used} 8', f'r = call cgView h {tag} {key}',
                           f'if r != {int(data is not None)} goto bad'))
            if data is not None:
                expected.extend(data)
                source.extend(('len = load64 h 8', f'if len != {len(data)} goto bad',
                               'r = call dump b len', 'if r != len goto bad'))

        view(20, 0, b'0::/a/b\n')
        view(21, 0, b'0::/\n')
        view(32 + 12345, 0, b'0::/a/b\n')
        view(32 + 10, 0, b'0::/\n')  # thread resolves to init, not its stale key
        for tag in (0, 19, 30, 31, 32, 33, 32 + 9, 32 + 12346, 0xffffffffffffffff):
            view(tag, 0, None)
        for pid in (2, 0x7fffffff, 0x80000000):
            source.append(f'store64 t {pid} 8')
            view(32 + pid, 0, b'0::/a/b\n' if pid <= 0x7fffffff else None)
        source.append('store64 t 12345 8')
        view(22, 0, b'\n')
        view(23, 0, None)
        view(24, 0, b'1\n')
        view(24, 'a', b'')
        view(24, 'l', b'12345\n')
        view(25, 'a', b'')
        view(25, 0, b'')
        view(26, 'a', b'populated 1\nfrozen 0\n')
        view(26, 'n', b'populated 0\nfrozen 0\n')
        view(27, 0, b'')
        view(27, 'a', b'')
        view(28, 'l', b'domain\n')
        for tag in (26, 28, 29):
            view(tag, 0, None)
        # Force failure at every write boundary, including final LF.
        for tag, sizes in [(20, (0, 3, 7)), (32 + 12345, (0, 3, 7)), (22, (0,)),
                            (24, (0, 5)), (26, (0, 10, 11, 12, 20))]:
            for room in sizes:
                view(tag, 'l', None, 131072 - room)
        source.append('store64 t n 1496')
        view(26, 'a', b'populated 0\nfrozen 0\n')
        source.append('store64 t 0 1496')
        view(32 + 12345, 0, b'0::/\n')
        view(24, 0, b'1\n12345\n')
        source.append('store64 t l 1496')
        for path in ('notGroup', 'mountName'):
            source.extend((f'p = addr {path}', 'store64 l p'))
            view(20, 0, None)
        source.append('store64 l 0')
        view(20, 0, None)
        source.append('store64 t 4')
        view(32 + 12345, 0, None)
        view(20, 0, None)
        source.extend(('return 0', 'bad:', 'return 1', 'end'))
        (self.cwd / 'Probe.form').write_text('\n'.join(source) + '\n')
        for args in [(FORM, '--assembly', 'Probe.form', 'probe.s', '--unverified'),
                     ('as', '--64', 'probe.s', '-o', 'probe.o'),
                     ('ld', '-static', '-o', 'probe', 'probe.o'), ('./probe',)]:
            result = self.tool(*args)
            self.assertEqual(result.returncode, 0, (result.stderr, result.stdout))
        self.assertEqual(result.stdout, expected)

    def test_repinned(self):
        for src in HERE.glob('*.form'):
            shutil.copyfile(src, self.cwd / src.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'GroupView.form'
        flow = self.cwd / 'GroupViewFlow.form'
        frame = self.cwd / 'frame'
        original, code, plan = (p.read_text() for p in (profile, source, flow))

        def check():
            return self.tool(FORM, '--proof-frame', source.name, frame)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Change the instruction AND its exact plan, then repin. The
        # independent rule must be what rejects each altered behavior.
        for law, before, after, old, new in [
            ('Busy', 'i = 0\nscan:', 'i = 1\nscan:', 'scan key (lit 0x0)', 'scan key (lit 0x1)'),
            ('Scan', 'if i >= 256 goto empty', 'if i >= 255 goto empty',
             'lt i (lit 0x100) (slot i (fun (t : V) => live t (fun (x : V) =>\n    eq x z next (eq key',
             'lt i (lit 0xff) (slot i (fun (t : V) => live t (fun (x : V) =>\n    eq x z next (eq key'),
            ('Scan', 'call nsInside p q', 'call nsInside q p', 'inside p q', 'inside q p'),
            ('Scan', 'if x == 0 goto next', 'if x == 1 goto next',
             'eq x z next (eq key', 'eq x (lit 0x1) next (eq key'),
            ('Render', 'tag < 34', 'tag < 33', 'lt tag (lit 0x22)', 'lt tag (lit 0x21)'),
            ('Render', 'tag >= 2147483680', 'tag >= 2147483681',
             'lt tag (lit 0x80000020)', 'lt tag (lit 0x80000021)'),
            ('Render', 'tag - 32', 'tag - 31', 'sat tag (lit 0x20)', 'sat tag (lit 0x1f)'),
            ('Render', 'tag == 25 goto done', 'tag == 25 goto line', '0x19) done', '0x19) line'),
            ('Render', 'tag == 27 goto done', 'tag == 27 goto line', '0x1b) done', '0x1b) line'),
            ('Render', 'tag == 22 goto cmdline', 'tag == 23 goto cmdline', '0x16) cmdline', '0x17) cmdline'),
            ('Render', 'x = load64 p 72', 'x = load64 p 80',
             'read64 arena (lit 0x48)', 'read64 arena (lit 0x50)'),
            ('Render', 'p = load64 p 128', 'p = load64 p 120',
             'read64 arena (lit 0x80)', 'read64 arena (lit 0x78)'),
            ('Render', 'tag - 20', 'tag - 19', 'sat tag (lit 0x14)', 'sat tag (lit 0x13)'),
            ('Render', 'if t == 0 goto fail', 'if t == 1 goto fail', 'eq t z fail', 'eq t (lit 0x1) fail'),
            ('Render', 'if x != 6 goto fail', 'if x != 5 goto fail', 'eq x (lit 0x6)', 'eq x (lit 0x5)'),
            ('Render', 'p = p + 14', 'p = p + 13', 'plus p (lit 0xe)', 'plus p (lit 0xd)'),
            ('Render', 'call cgBusy key', 'call cgBusy tag', 'busy key (fun', 'busy tag (fun'),
            ('List', 'if x == 0 goto skip', 'if x == 1 goto skip',
             'eq x z next (home', 'eq x (lit 0x1) next (home'),
            ('List', 'if h != key goto skip', 'if h != out goto skip', 'eq h key (emit', 'eq h out (emit'),
            ('List', 'load64 t 8', 'load64 t 16', 'read64 t (lit 0x8)', 'read64 t (lit 0x10)'),
            ('List', 'if ok == 0 goto fail\nskip:', 'if ok == 1 goto fail\nskip:',
             '(check next)', '(fun (v : V) => eq v (lit 0x1) (ret z) next)'),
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
                updated, count = re.subn(r'(?m)^module GroupView [0-9a-f]{64}$',
                                         'module GroupView ' + digest[1].decode(), original)
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration GV{law}Checked failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
