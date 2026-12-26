"""Scoped openat2 walks, final symlink handles and repinned resolver controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

static int probe(int dir, const char *path, unsigned resolve, unsigned flags, int expected) {
    unsigned long how[] = {flags, 0, resolve};
    int fd = syscall(437, dir, path, how, sizeof how);
    int result = fd < 0 ? errno : 0;
    if (fd >= 0) {
        struct stat st;
        if (flags & O_PATH) {
            if (fstat(fd, &st) || !S_ISLNK(st.st_mode)) return 1;
        } else {
            char c;
            if (read(fd, &c, 1) != 1 || c != 'X') return 1;
        }
        close(fd);
    }
    printf("%s %u %d\n", path, resolve, result);
    return result != expected;
}
int main(void) {
    if (mkdir("box",0700) || mkdir("box/sub",0700)) return 1;
    int d = open("box",O_RDONLY|O_DIRECTORY);
    int f = openat(d,"marker",O_CREAT|O_EXCL|O_RDWR,0600);
    if (f < 0 || write(f,"X",1)!=1 || close(f)) return 2;
    if (symlinkat("/marker",d,"abs") || symlinkat("../box/marker",d,"escape") ||
        symlinkat("sub",d,"dir") || symlinkat("/missing",d,"dangling") ||
        symlinkat("../marker",d,"sub/up") || symlinkat("/marker",d,"sub/root")) return 3;
#define TRY(path,mask,flags,err) if (probe(d,path,mask,flags,err)) return __LINE__
    TRY("/marker",8,0,EXDEV);
    TRY("../box/marker",8,0,EXDEV);
    TRY("sub/../../box/marker",8,0,EXDEV);
    TRY("sub/../marker",8,0,0);
    TRY("escape",8,0,EXDEV);
    TRY("abs",8,0,EXDEV);
    TRY("dangling",8,0,EXDEV);
    TRY("dangling",16,0,ENOENT);
    TRY("//marker",16,0,0);
    TRY("sub/../../../marker",16,0,0);
    TRY("sub/root",16,0,0);
    TRY("sub/up",10,0,0);
    TRY("dir/up",4,0,ELOOP);
    TRY("dir/",4,O_PATH|O_NOFOLLOW,ELOOP);
    TRY("abs",12,0,ELOOP);
    TRY("abs",4,O_PATH|O_NOFOLLOW,0);
    TRY("dangling",8,O_PATH|O_NOFOLLOW,0);
    TRY("marker",24,0,EINVAL);
    if (chdir("box")) return 4;
    d = AT_FDCWD;
    TRY("abs",16,0,0);
    TRY("../box/marker",8,0,EXDEV);
    puts("ok");
    return 0;
}
'''


class ScopedNames(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def native(self):
        binary = self.cwd / 'scopednames'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(result.stdout.endswith(b'ok\n'))
        return binary, result.stdout

    def test_linux_reference(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/scopednames', binary, '--', '/scopednames'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_scopednames(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        source = self.cwd / 'Names.form'
        plans = {self.cwd / name: (HERE / name).read_text()
                 for name in ('ResolveFlow.form', 'NamesFlow.form')}
        pinned, code = profile.read_bytes(), source.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Names.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, before, after, coordinated in (
            ('ScopeOutputChecked', 'q = which & 1\n', 'q = which & 3\n',
             ('mul (band which (lit 0x1)', 'mul (band which (lit 0x3)')),
            ('ScopeFloorChecked', 'if n != fd goto ascend', 'if n != p goto ascend',
             ('eq n floor', 'eq n p')),
            ('ScopeLinkLoopChecked', 'q = which & 1024', 'q = which & 512',
             ('band which (lit 0x400)', 'band which (lit 0x200)')),
            ('ScopeLinkRootChecked', 'n = fd\ngoto component', 'n = prev\ngoto component',
             ('(resume floor)', '(resume parent)')),
            ('ScopeEnterChecked', 'mntEdge buf n which 0\nerr = 18\nif q != 0 goto bad\nif slash',
             'mntEdge buf n which 1\nerr = 18\nif q != 0 goto bad\nif slash',
             ('edge buf total which z (fun', 'edge buf total which one (fun')),
            ('ScopeExitChecked', 'ascend:\nq = call mntEdge buf n which 0',
             'ascend:\nq = call mntEdge buf n 0 0',
             ('let ascend := edge buf n which z', 'let ascend := edge buf n z z')),
            ('ScopeJumpChecked', 'call mntEdge buf n which 1', 'call mntEdge buf n which 0',
             ('edge buf parent which one', 'edge buf parent which z')),
            ('RootGateChecked', 'call bvZone path ok 1', 'call bvZone path ok 0',
             ('zone path n (lit NamesOne)', 'zone path n (lit NamesZero)')),
            ('CreateGateChecked', 'if ok == 5 goto bad', 'if ok == 4 goto bad',
             ('eq i (lit 0x5) denied', 'eq i (lit 0x4) denied')),
            ('CreateGateChecked', 'if ok == 6 goto cgroup', 'if ok == 7 goto cgroup',
             ('eq i (lit 0x6) group next', 'eq i (lit 0x7) group next')),
            ('GroupGateChecked', 'if ok != 6 goto ordinary', 'if ok != 5 goto ordinary',
             ('eq i (lit 0x6) (eq nr', 'eq i (lit 0x5) (eq nr')),
            ('GroupGateChecked', 'if nr != 84 goto bad', 'if nr != 87 goto bad',
             ('eq nr (lit 0x54) clear', 'eq nr (lit 0x57) clear')),
            ('GroupGateChecked', 'if ok == 0 goto remove', 'if ok == 1 goto remove',
             ('eq status (lit 0x0) detach', 'eq status (lit 0x1) detach')),
            ('fsMeta_resolve', 'call nsLen dest', 'call nsLen path', None),
            ('fsMeta_resolve', 'call bvZone dest ok 1', 'call bvZone path ok 1', None),
            ('fsMeta_resolve', 'call bvZone dest ok 1', 'call bvZone dest ok 0', None),
            ('fsMeta_resolve', 'call bvZone dest ok 1\nerr = 16',
             'call bvZone dest ok 1\nerr = 18', None),
            ('RenameDispatchChecked', 'call bvZone dest ok 1\nerr = 16\nif ok != 0 goto bad',
             'call bvZone dest ok 1\nerr = 16\nif ok != 1 goto bad',
             ('      (bound dest (fun (minor : V) => eq minor (lit NamesZero)',
              '      (bound dest (fun (minor : V) => eq minor (lit NamesOne)')),
            ('RenameDispatchChecked', 'call apiCross path dest', 'call apiCross dest dest',
             ('cross path dest (fun (zone', 'cross dest dest (fun (zone')),
            ('RenameBitsChecked', 'if flags > 2 goto bad', 'if flags > 3 goto bad',
             ('lt two flags (ret (wrap', 'lt (lit 0x3) flags (ret (wrap')),
            ('RenameDispatchChecked', 'if flags == 2 goto exchange', 'if flags == 1 goto exchange',
             ('eq flags (lit 0x2) (exchange', 'eq flags (lit 0x1) (exchange')),
            ('RenameDispatchChecked', 'call nsExchange v dest', 'call nsExchange dest v',
             ('exchange node dest (fun (result', 'exchange dest node (fun (result')),
            ('ScopeReservedChecked', '0xffffffffffffe0fe', '0x7fffffffffffe0fe',
             ('0xffffffffffffe0fe', '0x7fffffffffffe0fe')),
        ):
            with self.subTest(segment=segment, mutation=after):
                profile.write_bytes(pinned)
                self.assertEqual(code.count(before), 1)
                source.write_text(code.replace(before, after))
                if coordinated:
                    self.assertEqual(sum(p.count(coordinated[0]) for p in plans.values()), 1)
                for flow, plan in plans.items():
                    flow.write_text(plan.replace(*coordinated) if coordinated else plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Names [0-9a-f]{64}$',
                                         b'module Names ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                declaration = segment if coordinated else 'ArchFlow_' + segment
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
