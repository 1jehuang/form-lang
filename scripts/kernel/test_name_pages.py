"""Host-only namespace regression against checked assembly and repinned plans."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

if __package__:
    from .guest_admission import admit, request_tail
else:
    from guest_admission import admit, request_tail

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
U arena[17]; /* Inert 136-byte boot record, no converted archive. */
extern U *fsAt(U), *nsAdd(char *, U, U, U, U), *fsNode(char *);
extern U mntEdge(char *, U, U, U), nsExchange(U *, char *);
char fdNullPath[]="/dev/null", fdRandomPath[]="/dev/urandom", linkScratch[4096];
char fdBlockingRandom[]="/dev/random", fdZeroPath[]="/dev/zero", fdFullPath[]="/dev/full";
static unsigned slabs, calls, fail;
static U *nodes[65536];
void *fk_1_kAlloc(U n) {
    if (!calls++) assert(n == 8192);
    if (fail == 2) return NULL;
    if (n == 4096) {
        if (fail) return NULL;
        slabs++;
    }
    return calloc(1,n);
}
U fk_2_kStrEq(char *a,char *b) { return !strcmp(a,b); }
void fk_2_kZero(void *dst,U n) { memset(dst,0,n); }
void *fk_3_kCopy(void *d,void *s,U n) { return memcpy(d,s,n); }
/* This boundary fixture models ordinary image bindings, not --root. */
U fk_0_imageUid(void) { return 1000; }
/* No live group traversal or group rendering in the ordinary namespace. */
void fk_0_taskSelf(void) { abort(); }
void fk_1_taskAt(void) { abort(); }
void fk_2_procByte(void) { abort(); }
void fk_2_procNumber(void) { abort(); }
void fk_2_procText(void) { abort(); }
static unsigned boot;
U fk_0_procBoot(void) {
    assert(!boot && !nsState[5] && fsNode("/proc/self/fd"));
    boot = 1;
    return 1;
}
U fk_0_rdBoot(void) {
    assert(boot == 1 && nsState[5] == 1);
    boot = 2;
    return 1; /* ordinary bindings, empty image list */
}
void fk_1_rdParents(void) { abort(); }
U fk_1_imagePath(U i) { assert(boot == 2 && !i); boot = 3; return 0; }
void fk_1_imageSize(void) { abort(); }
void fk_1_imageFile(void) { abort(); }
void fk_1_fdLookup(void) { abort(); }
/* A successful exchange publishes both names before either move notice.
   No watch queue is attached in this namespace fixture. */
static unsigned moves;
U fk_2_watchMove(U *entry, char *old) {
    assert(entry && fsNode((char *)entry[0]) == entry);
    U *peer = fsNode(old);
    assert(peer && peer != entry);
    ++moves;
    return 0;
}
void fk_3_userOk(void) { abort(); }
void fk_3_userText(void) { abort(); }
U fk_0_ptyNodes(void) {
    assert(!nsState[5] && fsNode("/dev/shm") && !fsNode("/proc"));
    return 1;
}
int main(void) {
    assert(!arena[9]); /* empty legacy image */
    assert(fsInit() && boot == 3 && nsState[1]==12 && slabs==1);
    assert(nsState[5]==12);
    assert(mntEdge("/proc",5,256,0) && !mntEdge("/pro",4,256,0));
    assert(!mntEdge("/process",8,256,1) && !mntEdge("/proc",5,0,0));
    assert(mntEdge("/proc/self",10,256,1) && !mntEdge("/proc/self",10,256,0));
    assert(fsNode("/dev/shm")[4] == 0x43ff && fsNode("/proc/self/fd")[4] == 0x416d);
    assert(fsNode(fdZeroPath)[4] == 0x21b6 && fsNode(fdFullPath)[4] == 0x21b6);
    assert(!nsAdd("/proc/self/fd/4",1,2,3,4) && !nsAdd("/dev/shm2",1,2,3,4));
    assert(!nsAdd("/dev/pts/0",1,2,3,4) && !nsAdd("/dev/pts/ptmx",1,2,3,4));
    assert(!nsAdd("/dev/ptmx",1,2,3,4) && !nsAdd("/dev/tty",1,2,3,4));
    // Sixteen legal components fit under /q but not /replacement-long.
    char deep[4096]="/q";
    char *special[]={"/u","/long","/u/file","/long/file","/q","/replacement-long"};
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
            char *name=path;
            int dir=(i==13 || i==14 || (i>=17 && i<34));
            if (i>=13 && i<=18) name=special[i-13];
            if (i>=19 && i<=34) {
                size_t n=strlen(deep);
                deep[n]='/'; memset(deep+n+1,'d',254); deep[n+255]=0;
                name=deep;
            }
            nodes[i]=dir ? nsAdd(name,0x41c0,0,0,0) : nsAdd(name,0x8180,2,3,4);
            assert(nodes[i] && fsNode(name)==nodes[i]);
        } else nodes[i]=fsAt(i);
        assert(slabs==1+i/64 && nodes[i]==table[i/64]+8*(i%64));
        assert(nodes[i][5]==i+1 && !nodes[i][6] && !nodes[i][7]);
        nodes[i][6]=i+99;
    }
    assert(nsState[5]==12);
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
    assert(calls==before && moves==4);
    // Force the final descendant over the path bound, and separately fail
    // the pool allocation. Neither may detach even a single hash entry.
    static U snapshot[131072];
    memcpy(snapshot,(void *)nsState[2],sizeof snapshot);
    assert(nsExchange(nodes[17],"/replacement-long")==(U)-36);
    assert(calls==before && fsNode(deep)==nodes[34]);
    assert(!memcmp(snapshot,(void *)nsState[2],sizeof snapshot));
    fail=2;
    assert(nsExchange(nodes[13],"/long")==(U)-12);
    fail=0;
    assert(calls==before+1 && moves==4 && !memcmp(snapshot,(void *)nsState[2],sizeof snapshot));
    for (U i=13;i<=18;i++) assert(fsNode(special[i-13])==nodes[i]);
    // Identical suffixes: publishing one tree before detaching both would
    // overwrite the other half of the transposition.
    assert(!nsExchange(nodes[13],"/long"));
    assert(fsNode("/u/file")==nodes[16] && fsNode("/long/file")==nodes[15]);
    assert(!nsExchange(nodes[13],"/u"));
    for (U i=13;i<=18;i++) assert(fsNode(special[i-13])==nodes[i]);
    assert(calls==before+3 && moves==8 && fsNode(deep)==nodes[34]);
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
        self.suffix = request_tail(self.profile.read_bytes(), (self.root / 'Build.form').read_text())
        checks, units = admit(SRC, FORM)
        for proc in ('fsInit', 'fsInit_fileLoop', 'acBind', 'acOwner', 'acRam'):
            self.assertIn('checked ArchFlow_' + proc + ' by term', checks)
        self.units = dict(units)

    def form(self, *args, check=True):
        pin = "2:" + hashlib.sha256(self.profile.read_bytes()).hexdigest() + self.suffix
        return subprocess.run([FORM, args[0], "--architecture", pin, *args[1:]], cwd=self.root,
                              text=True, capture_output=True, check=check)

    def test_boundaries(self):
        sources = ['Names', 'NewcName', 'Mount', 'ApiMount', 'Exchange', 'GroupIndex',
                   'GroupMake', 'GroupPid', 'GroupTask', 'GroupView']
        for unit in sources:
            # Drop unrelated procedures, not any dependency of fsInit.
            asm = self.root / (unit + '.s')
            asm.write_bytes(self.units[asm.name])
            asm.write_text(re.sub(r'(?m)^\.globl (\w+)\n(?=\.globl fk_)',
                                  r'.section .text.\1,"ax"\n.globl \1\n', asm.read_text()))
        (self.root / 'test.c').write_text(HARNESS)
        subprocess.run(['cc', '-no-pie', '-Wl,--gc-sections', *(unit + '.s' for unit in sources), 'test.c', '-o', 'test'],
                       cwd=self.root, check=True)
        subprocess.run([self.root / 'test'], cwd=self.root, check=True, timeout=30)

    def test_repinned(self):
        source = self.root / 'Names.form'
        original = source.read_text()
        for old, new, proc in [('i = i & 63', 'i = i & 31', 'fsAt'),
                               ('offset = n & 0xffc0', 'offset = n & 0xff80', 'nsAdd'),
                               ('kAlloc 8192', 'kAlloc 4096', 'fsInit'),
                               ('store64 s n 40', 'store64 s i 40', 'fsInit_fileLoop'),
                               ('call acRam mode', 'call acRam kind', 'fsInit_fileLoop'),
                               ('call acBind meta p', 'call acBind data p', 'fsInit_fileLoop')]:
            with self.subTest(proc=proc):
                self.assertEqual(original.count(old), 1)
                source.write_text(original.replace(old, new, 1))
                stale = self.form('--check', 'Names.form', check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.profile.write_text(re.sub(r'(?m)^module Names .*$', 'module Names '+digest[1],
                                               self.profile.read_text()))
                bad = self.form('--check', 'Names.form', check=False)
                self.assertEqual(bad.returncode, 1)
                self.assertIn('ArchFlow_'+proc+' failed type checking', bad.stderr)


if __name__ == '__main__':
    unittest.main()
