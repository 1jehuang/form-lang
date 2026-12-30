"""Exercise actual procRender and bounded emitters for ordinary and root archives."""
import subprocess
import unittest

import test_mountproc as base
from test_procemit import HOST


ROWS = [
    (1, '/', 'tmpfs', 'rw'),
    (1, '/proc', 'proc', 'ro,nosuid,nodev,noexec'),
    (1, '/dev', 'tmpfs', 'rw,nosuid'),
    (3, '/dev/shm', 'tmpfs', 'rw,nosuid,nodev'),
    (1, '/run', 'tmpfs', 'rw,nosuid,nodev'),
    (1, '/sys', 'tmpfs', 'ro,nosuid,nodev,noexec'),
    (6, '/sys/fs/cgroup', 'cgroup2', 'rw,nosuid,nodev,noexec'),
    (3, '/dev/pts', 'devpts', 'rw,nosuid'),
]


class ApiProc(unittest.TestCase):
    setUp = base.MountProc.setUp
    check_mutations = base.MountProc.check_mutations

    def test_native(self):
        def body(name):
            return (base.HERE / (name + '.form')).read_text().split('system implements Architecture')[1]

        file = body('ProcFile')
        head, tail = file.split('proc procTagLive ')
        marker = 'string pvShared '
        _, rows = tail.split(marker)
        # procApi shares the mount marker with the API filesystem code.
        cgtype, = (s for s in body('ApiMount').splitlines() if s.startswith('string mtCgType '))
        source = HOST + body('ProcEmit') + cgtype + '\n' + head + marker + rows
        source += """
space archiveState 40
space volumeLive 8
space nsOrigins 8
space bvBinds 512
space bvModes 25
space bvPeers 208
"""
        for module, name in [('Archive', 'imageOwner'), ('Identity', 'imageUid'),
                             ('ApiMount', 'bootActive zone'), ('ApiMount', 'mtWrite dev'),
                             ('ApiMount', 'bvSlot minor'), ('ApiMount', 'bvLive minor'),
                             ('ApiMount', 'bvGroup minor'), ('ApiMount', 'bvReadOnly minor'),
                             ('Mount', 'mtAttached')]:
            start = 'proc ' + name + '\n'
            _, rest = body(module).split(start)
            source += start + rest[:rest.index('\nend\n')] + '\nend\n'
        # Trap if dispatch ever leaves the three report tags.
        source += '''
machine fk_2_procArgs:
machine fk_2_procIdentity:
machine fk_2_procMaps:
machine fk_2_procSystem:
machine ud2
proc probe
local h b p s r n start
h = addr hdr
b = addr arena
store8 b 91
b = b + 1
store64 h b
p = b + 131072
store8 p 93
s = addr archiveState
r = addr source
store64 s r
'''
        expected = ''
        # Legacy archives, each missing attachment condition, private and shared.
        views = [(False, 0, 0, 0), (True, 0, 0, 0), (False, 1, 1, 42),
                 (True, 0, 1, 42), (True, 1, 0, 42), (True, 1, 1, 0), (True, 1, 1, 42)]
        for case, (root, live, origin, group) in enumerate(views):
            source += f"""
store64 r 0
s = addr volumeLive
store64 s {live}
s = addr nsOrigins
store64 s {origin}
s = addr bvPeers
store64 s {group} 200
"""
            if root:
                source += 'store64 r 0x524942414d524f46\n'
            reports = {17: '', 18: '', 19: ''}
            types = []
            for i, (parent, path, fs, opts) in enumerate(ROWS[:8 if root else 2], 1):
                reports[17] += f'{i} {parent} 0:{i} / {path} {opts},noatime - {fs} {fs} {opts[:2]}\n'
                reports[18] += f'{fs} {path} {fs} {opts},noatime 0 0\n'
                if fs not in types:
                    types.append(fs)
                    reports[19] += f'nodev\t{fs}\n'
            if root and live and origin:
                peer = f' shared:{group}' if group else ''
                reports[17] += f'25 1 0:25 / /persist rw,noatime{peer} - btrfs form-persist rw\n'
                reports[18] += 'form-persist /persist btrfs rw,noatime 0 0\n'
                reports[19] += '\tbtrfs\n'
            for tag, text in reports.items():
                expected += text
                # Every shorter capacity must fail, including a missing final LF.
                source += f'''
start = 131072
short{tag}{case}:
store64 h start 8
r = call procRender h {tag}
if r != 0 goto bad
n = load64 h 8
if n > 131072 goto bad
start = start - 1
if start > {131072 - len(text)} goto short{tag}{case}
store64 h start 8
r = call procRender h {tag}
if r != 1 goto bad
n = load64 h 8
if n != 131072 goto bad
r = b + start
r = call dump r {len(text)}
if r != {len(text)} goto bad
r = load8 p
if r != 93 goto bad
r = addr arena
r = load8 r
if r != 91 goto bad
r = addr source
'''
        source += 'return 0\nbad:\nreturn 1\nend\n'
        (self.cwd / 'Probe.form').write_text(source)
        for cmd in ([base.FORM, '--assembly', '--unverified', 'Probe.form', 'probe.s'],
                    ['as', 'probe.s', '-o', 'probe.o'], ['ld', 'probe.o', '-o', 'probe']):
            subprocess.run(cmd, cwd=self.cwd, check=True, timeout=30)
        self.assertEqual(subprocess.check_output([self.cwd / 'probe'], timeout=10), expected.encode())

    def test_repinned(self):
        code = (base.HERE / 'ProcFile.form').read_text()
        pairs = code[code.index('x = addr pfNodev'):code.index('ordinary:')]
        info = pairs[pairs.index('I6:'):pairs.index('I8:')]
        self.check_mutations([
            ('ProcFile', 'ProcApiChecked', pairs, pairs.replace('if x == 0 goto bad', 'if x != 0 goto bad'),
             ('eq x (lit PFWord0) no next', 'eq x (lit PFWord0) next no')),
            ('ProcFile', 'ProcApiChecked', pairs,
             pairs.replace('mtCgType', '@').replace('pfPts', 'mtCgType').replace('@', 'pfPts'),
             ('row pfCgroup (tab (last pfPts', 'row pfPts (tab (last pfCgroup')),
            ('ProcFile', 'ProcApiChecked', 'x != 0 goto ordinary', 'x != 1 goto ordinary',
             ('eq uid (lit PFWord0)', 'eq uid (lit PFWord1)')),
            ('ProcFile', 'ProcApiChecked', 'tag == 0x11 goto info\nif tag == 0x12 goto mounts\nx',
             'tag == 0x11 goto mounts\nif tag == 0x12 goto info\nx',
             ('info (eq tag mountTag mounts types)', 'mounts (eq tag mountTag info types)')),
            ('ProcFile', 'ProcApiChecked', info,
             info.replace('pfI6', '@').replace('pfI7', 'pfI6').replace('@', 'pfI7'),
             ('pfI6 prI6 pwI6 (groups pfI7', 'pfI7 prI6 pwI6 (groups pfI6')),
            ('ProcFile', 'ProcApiChecked', 'x = call procByte h 10\nreturn x\nordinary:',
             'x = call procByte h 9\nreturn x\nordinary:', ('let last := fun (p : V) => procText h p (check (procByte h (lit PFHexa) ret)',
                                                'let last := fun (p : V) => procText h p (check (procByte h (lit PFHex9) ret)')),
            ('ProcFile', 'ProcMountChecked', 'r == 0 goto bad\nr = call procAList',
             'r == 1 goto bad\nr = call procAList', ('eq y (lit PFWord0) bad (procApi',
                                                 'eq y (lit PFWord1) bad (procApi')),
        ])


if __name__ == '__main__':
    unittest.main()
