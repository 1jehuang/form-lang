"""Compare mapping snapshots against Linux and check proof admission."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static char buf[131073];
static int snapshot(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 0;
    size_t n = 0;
    ssize_t r = -1;
    while (n < sizeof buf-1 && (r=read(fd,buf+n,997))>0) n+=r;
    buf[n] = 0;
    return !close(fd) && n && !r && buf[n-1]=='\n';
}
static int statm(unsigned long *size, unsigned long *rss) {
    unsigned long x[5];
    return snapshot("/proc/self/statm") &&
        sscanf(buf,"%lu %lu %lu %lu %lu %lu %lu",size,rss,x,x+1,x+2,x+3,x+4)==7 &&
        *rss && *rss <= *size;
}
static int maps(void) { return snapshot("/proc/self/maps"); }
static int region(char *base, unsigned pages, const char *expect) {
    unsigned long lo,hi,a=(unsigned long)base,b=a+4096*pages;
    char mode[5];
    for (char *p=buf; p && *p; p=strchr(p,'\n')) {
        if (*p=='\n') ++p;
        if (!*p) break;
        if (sscanf(p,"%lx-%lx %4s",&lo,&hi,mode)!=3 || hi<=lo) return 0;
        if (a<hi && lo<b) return expect && lo<=a && hi>=b && !strcmp(mode,expect);
    }
    return !expect;
}
int main(void) {
    unsigned long base, size, before, after;
    enum { P=4096, N=2048 };
    CHECK(maps() && region(NULL,1,NULL));
    CHECK(statm(&base,&before));
    char *p=mmap(NULL,N*P,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    CHECK(p!=MAP_FAILED);
    CHECK(statm(&size,&before) && size==base+N);
    CHECK(maps() && region(p,N,"rw-p"));
    for (int i=0;i<N;i++) p[P*i]=42;
    CHECK(!mprotect(p+P,P,PROT_NONE));
    CHECK(!mprotect(p+2*P,P,PROT_READ));
    CHECK(maps() && region(p,1,"rw-p") && region(p+P,1,"---p") &&
          region(p+2*P,1,"r--p") && region(p+3*P,N-3,"rw-p"));
    /* Linux batches RSS accounting. Require growth, not exact equality. */
    CHECK(statm(&size,&after) && size==base+N && after>before);
    CHECK(!mprotect(p+P,2*P,PROT_READ|PROT_WRITE));
    CHECK(maps() && region(p,N,"rw-p") && p[P]==42);
    CHECK(!munmap(p,N*P));
    CHECK(maps() && region(p,N,NULL));
    CHECK(statm(&size,&after) && size==base);
    p=mmap(NULL,P,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
    CHECK(p!=MAP_FAILED && maps() && region(p,1,"rw-s"));
    CHECK(!munmap(p,P));
    puts("maps statm ok");
}
'''


class ProcMaps(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'procmaps'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'maps statm ok\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procmaps', binary, '--', '/procmaps'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=120)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for module in ('Architecture', 'ProcMaps', 'ProcMapsFlow', 'ProcMapsLaw', 'Words'):
                shutil.copyfile(HERE / (module + '.form'), root / (module + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            source = root / 'ProcMaps.form'
            plan = root / 'ProcMapsFlow.form'
            code, flow = source.read_text(), plan.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', source.name, frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, original, changed in (
                ('ArchFlow_procMaps_scan', 'pgWalk va 0', 'pgWalk va 1', '', ''),
                ('ArchFlow_procMaps_scan', '0x000ffffffffff000', '0x1', '', ''),
                ('ArchFlow_procMaps_scan', 'rights == prior', 'rights != prior', '', ''),
                ('PmScanGuard', 'pgWalk va 0', 'pgWalk va 1',
                 'walk va z', 'walk va one'),
                ('PmScanGuard', 'pmStat out total resident\nreturn t',
                 'pmStat out total prior\nreturn t',
                 'stat out total resident', 'stat out total prior'),
                ('PmScanGuard', 'rights = rights | t', 'rights = rights | bits',
                 'bor p (band bits (lit 0x40000000000000))', 'bor p bits'),
                ('PmLeafGuard', 'bits & 4', 'bits & 2',
                 'band bits (lit 0x4)', 'band bits (lit 0x2)'),
                ('PmStepGuard', 'slot == 21', 'slot == 22',
                 'eq slot (lit 0x15)', 'eq slot (lit 0x16)'),
                ('PmStepGuard', 'n <= va', 'n <= slot', 'lt va n', 'lt slot n'),
                ('PmLineGuard', 'procHex out start\nif ok == 0', 'procHex out start\nif ok != 0',
                 'hex out start (check', 'hex out start (inverted'),
                ('PmStatGuard', 'procNumber out total\nif ok == 0', 'procNumber out total\nif ok != 0',
                 'number out total (check', 'number out total (inverted'),
            ):
                with self.subTest(declaration=declaration, mutation=after):
                    profile.write_bytes(pinned)
                    self.assertEqual(code.count(before), 1)
                    source.write_text(code.replace(before, after))
                    mutant = flow
                    if original:
                        self.assertEqual(flow.count(original), 1)
                        mutant = flow.replace(original, changed)
                    if 'inverted' in changed:
                        start = mutant.rindex('  let check :=', 0, mutant.index(changed))
                        mutant = (mutant[:start] + '  let inverted := fun (next : R) (ok : V) => '
                                  'eq ok z next (ret z);\n' + mutant[start:])
                    plan.write_text(mutant)
                    stale = check()
                    self.assertEqual(stale.returncode, 1, stale.stderr)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module ProcMaps [0-9a-f]{64}$',
                                             b'module ProcMaps ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr,
                                     f'declaration {declaration} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
