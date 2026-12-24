"""FIFO identity, byte and peer lifetime, plus coordinated Sys/flow mutations."""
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
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#define OK(x) do { if (!(x)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); return 1; } } while (0)
#define NO(x,e) do { errno = 0; OK((x) == -1 && errno == (e)); } while (0)
static int events(int fd) {
    struct pollfd p = {fd,POLLIN,0};
    return poll(&p,1,0) < 0 ? -1 : p.revents;
}
int main(int argc, char **argv) {
    char b[10];
    if (argc == 2) OK(chdir("/tmp")==0);
    umask(0);
    OK(!mkfifo("chan",0600));
    NO(open("chan",O_WRONLY|O_NONBLOCK),ENXIO);
    int read1 = open("chan",O_RDONLY|O_NONBLOCK);
    OK(read1 >= 0 && events(read1) == 0 && read(read1,b,1)==0);
    int wr = open("chan",O_WRONLY|O_NONBLOCK);
    OK(wr >= 0 && events(read1) == 0);
    NO(read(read1,b,1),EAGAIN);
    int other = dup(wr);
    OK(other >= 0 && !close(wr));
    OK(write(other,"AB",2)==2 && events(read1)==POLLIN);
    OK(!close(other) && events(read1)==(POLLIN|POLLHUP));
    OK(read(read1,b,2)==2 && b[0]=='A' && b[1]=='B');
    int read2 = open("chan",O_RDONLY|O_NONBLOCK);
    OK(read2 >= 0 && events(read1)==POLLHUP && events(read2)==0);
    OK(!rename("chan","other"));
    int rw = open("other",O_RDWR);
    OK(rw >= 0 && !events(read1) && !events(read2));
    OK(!unlink("other") && !mkfifo("other",0600));
    NO(open("other",O_WRONLY|O_NONBLOCK),ENXIO);
    OK(write(rw,"z",1)==1 && read(read2,b,1)==1 && *b=='z');
    OK(!close(rw) && events(read1)==POLLHUP && events(read2)==POLLHUP);
    OK(!close(read1) && !close(read2));
    /* Last-close must discard unread data, even at the same inode. */
    for(int i=0;i<48;i++) {
        rw = open("other",O_RDWR|O_NONBLOCK);
        OK(rw>=0 && !events(rw));
        NO(read(rw,b,1),EAGAIN);
        OK(write(rw,"discard",7)==7 && !close(rw));
    }
    /* Wake survives a close or unlink before the sleeper can run. */
    int pid=fork(), status;
    OK(pid>=0);
    if(!pid) {
        int fd=open("other",O_RDONLY);
        if(fd<0 || read(fd,b,1)!=1 || *b!='X' || read(fd,b,1)!=0) _exit(4);
        _exit(0);
    }
    wr = open("other",O_WRONLY);
    OK(wr>=0 && !unlink("other"));
    OK(write(wr,"X",1)==1 && !close(wr));
    OK(waitpid(pid,&status,0)==pid && status==0);
    puts("fifo epochs and identity ok");
    return 0;
}
"""


class Fifo(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'fifo'
        subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        exe = self.probe()
        result = subprocess.run([exe], cwd=exe.parent, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'fifo epochs and identity ok\n'),
                         result.stderr)
        return exe, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                r = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/fifo', exe, '--', '/fifo', 'guest'],
                                   cwd=exe.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=45)
                self.assertEqual((r.returncode, r.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output + b'\nForm Kernel: exit 0x0 \n'),
                                 r.stderr)

    def test_shadow_extent(self):
        source = (HERE / 'Fifo.form').read_text()
        self.assertEqual(re.findall(r'(?m)^space fifoWaits (\d+)$', source), [str(256 * 24)])

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Fifo', 'FifoFlow', 'FifoLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Fifo.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('FifoSlotsSafe', 'i = i >> 13', 'i = i >> 14',
                 'shr (sat t base2) (lit 0xd)', 'shr (sat t base2) (lit 0xe)'),
                ('FifoSlotsSafe', 'i = i * 24', 'i = i * 16',
                 '(lit 0x18)) fifoWaits', '(lit 0x10)) fifoWaits'),
                ('FifoAdmission', 'bits = v & 256', 'bits = v & 128',
                 'band v6 (lit 0x100)', 'band v6 (lit 0x80)'),
                ('FifoPending', 'store64 slot now 16', 'store64 slot flags 16',
                 'write64 slot33 (lit 0x10) now', 'write64 slot33 (lit 0x10) flags'),
                ('FifoImmediate', 'rc >= 256 goto done\ncall fifoArrive',
                 'rc >= 257 goto done\ncall fifoArrive', 'lt rc40 (lit 0x100)', 'lt rc40 (lit 0x101)'),
                ('FifoInstalled', 'num >= 256 goto full', 'num >= 257 goto full',
                 'lt num (lit 0x100)', 'lt num (lit 0x101)'),
                ('FifoInstalled', 'store64 cell epoch', 'store64 cell 0',
                 'write64 cell7 (lit 0x0) epoch', 'write64 cell7 (lit 0x0) (lit 0x0)'),
                ('FifoTransfer', 'now == before', 'now == now', 'eq now before', 'eq now now'),
                ('FifoTransfer', 'rc < 256 goto done', 'rc < 257 goto done',
                 'lt rc18 (lit 0x100)', 'lt rc18 (lit 0x101)'),
                ('FifoCancelled', 'store64 slot 0\ncall fifoLeave', 'store64 slot p\ncall fifoLeave',
                 'write64 slot2 (lit 0x0) (lit 0x0)', 'write64 slot2 (lit 0x0) p3'),
                ('FifoReclaimed', 'store64 p 0 65576', 'store64 p 0 65568',
                 'write64 p (lit 0x10028) (lit 0x0)', 'write64 p (lit 0x10020) (lit 0x0)'),
                ('FifoHangup', 'if v == w goto both', 'if v == v goto both', 'eq v14 w15', 'eq v14 v14'),
            ):
                with self.subTest(law=law, old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Fifo.form', old, new), ('FifoFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Fifo [0-9a-f]{64}$',
                                             b'module Fifo ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
