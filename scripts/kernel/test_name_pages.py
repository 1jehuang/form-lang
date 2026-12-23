"""Host-only namespace regression against checked assembly and repinned plans."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

SRC = Path(__file__).resolve().parent
FORM = SRC.parents[1] / 'form'

HARNESS = r'''
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uintptr_t U;
extern U nsState[], fsInit(void);
extern U *fsAt(U), *nsAdd(char *, U, U, U, U), *fsNode(char *);
extern U mntEdge(char *, U, U, U), nsExchange(U *, char *);
char fdNullPath[]="/dev/null", fdRandomPath[]="/dev/urandom", linkScratch[4096];
char fdBlockingRandom[]="/dev/random", fdZeroPath[]="/dev/zero", fdFullPath[]="/dev/full";
static unsigned slabs, calls, fail;
static U *nodes[65536];
void *fk_1_kAlloc(U n) {
    if (!calls++) assert(n == 8192);
    if (n == 4096) {
        if (fail) return NULL;
        slabs++;
    }
    return calloc(1,n);
}
U fk_2_kStrEq(char *a,char *b) { return !strcmp(a,b); }
void fk_2_kZero(void *dst,U n) { memset(dst,0,n); }
void *fk_3_kCopy(void *d,void *s,U n) { return memcpy(d,s,n); }
U fk_1_imagePath(U i) { assert(!i); return 0; }
void fk_1_imageSize(void) { abort(); }
void fk_1_imageFile(void) { abort(); }
void fk_1_fdLookup(void) { abort(); }
void fk_2_watchEvent(void) { abort(); }
void fk_3_userOk(void) { abort(); }
void fk_3_userText(void) { abort(); }
U fk_0_ptyNodes(void) {
    assert(!nsState[5] && fsNode("/dev/shm") && !fsNode("/proc"));
    return 1;
}
U fk_0_procBoot(void) {
    assert(!nsState[5] && fsNode("/proc/self/fd"));
    return 1;
}
int main(void) {
    assert(fsInit() && nsState[1]==12 && slabs==1);
    assert(mntEdge("/proc",5,256,0) && !mntEdge("/pro",4,256,0));
    assert(!mntEdge("/process",8,256,1) && !mntEdge("/proc",5,0,0));
    assert(mntEdge("/proc/self",10,256,1) && !mntEdge("/proc/self",10,256,0));
    assert(fsNode("/dev/shm")[4] == 0x43ff && fsNode("/proc/self/fd")[4] == 0x416d);
    assert(fsNode(fdZeroPath)[4] == 0x21b6 && fsNode(fdFullPath)[4] == 0x21b6);
    assert(!nsAdd("/proc/self/fd/4",1,2,3,4) && !nsAdd("/dev/shm2",1,2,3,4));
    assert(!nsAdd("/dev/pts/0",1,2,3,4) && !nsAdd("/dev/pts/ptmx",1,2,3,4));
    assert(!nsAdd("/dev/ptmx",1,2,3,4) && !nsAdd("/dev/tty",1,2,3,4));
    U **table=(U **)nsState[0];
    for (U i=0;i<65536;i++) {
        if (i>=12) {
            char path[32];
            snprintf(path,sizeof path,"/n%lu",i);
            assert(!fsAt(i));
            if (i==64) {
                U cursor=nsState[6];
                fail=1;
                assert(!nsAdd(path,1,2,3,4));
                assert(!table[1] && !fsNode(path) && nsState[1]==64 && cursor==nsState[6]);
                fail=0;
            }
            nodes[i]=nsAdd(path,1,2,3,4);
            assert(nodes[i] && fsNode(path)==nodes[i]);
        } else nodes[i]=fsAt(i);
        assert(slabs==1+i/64 && nodes[i]==table[i/64]+8*(i%64));
        assert(nodes[i][5]==i+1 && !nodes[i][6] && !nodes[i][7]);
        nodes[i][6]=i+99;
    }
    unsigned before=calls;
    assert(!nsAdd("/full",1,2,3,4) && !fsAt(65536) && !fsAt(UINTPTR_MAX));
    for (U i=0;i<65536;i++) {
        assert(fsAt(i)==nodes[i] && nodes[i][5]==i+1 && nodes[i][6]==i+99 && !nodes[i][7]);
    }
    // No free name records remain. Swap the first and last mutable leaves
    // through the real index without allocating or moving either record.
    assert(!nsExchange(nodes[12],"/n65535"));
    assert(fsNode("/n12")==nodes[65535] && fsNode("/n65535")==nodes[12]);
    assert(!nsExchange(nodes[12],"/n12"));
    assert(fsNode("/n65535")==nodes[65535] && fsNode("/n12")==nodes[12]);
    assert(calls==before);
}
'''


class NamePages(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for src in SRC.glob('*.form'):
            shutil.copyfile(src, self.root / src.name)
        self.profile = self.root / 'Architecture.form'

    def form(self, *args, check=True):
        pin = hashlib.sha256(self.profile.read_bytes()).hexdigest()
        return subprocess.run([FORM, '--architecture', pin, *args], cwd=self.root,
                              text=True, capture_output=True, check=check)

    def test_boundaries(self):
        sources = ['Names', 'Mount', 'Exchange']
        for unit in sources:
            self.form('--assembly', unit + '.form', unit + '.s')
        (self.root / 'test.c').write_text(HARNESS)
        subprocess.run(['cc', '-no-pie', *(unit + '.s' for unit in sources), 'test.c', '-o', 'test'],
                       cwd=self.root, check=True)
        subprocess.run([self.root / 'test'], cwd=self.root, check=True, timeout=30)

    def test_repinned(self):
        source = self.root / 'Names.form'
        original = source.read_text()
        self.form('--check', 'Names.form')
        for old, new, proc in [('i = i & 63', 'i = i & 31', 'fsAt'),
                               ('offset = n & 0xffc0', 'offset = n & 0xff80', 'nsAdd'),
                               ('kAlloc 8192', 'kAlloc 4096', 'fsInit')]:
            with self.subTest(proc=proc):
                source.write_text(original.replace(old, new, 1))
                stale = self.form('--check', 'Names.form', check=False)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.profile.write_text(re.sub(r'(?m)^module Names .*$', 'module Names '+digest[1],
                                               self.profile.read_text()))
                bad = self.form('--check', 'Names.form', check=False)
                self.assertEqual(bad.returncode, 1)
                self.assertIn('ArchFlow_'+proc+' failed type checking', bad.stderr)


if __name__ == '__main__':
    unittest.main()
