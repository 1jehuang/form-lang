"""Unix98 controls: Linux differential and repinned flow/safety rejection."""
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
#include <errno.h>
#include <fcntl.h>
#include <pty.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) {printf("failed %d errno %d\n", __LINE__, errno); return 1;} } while (0)
#define FAIL(x,e) do {errno=0; CHECK((x)==-1 && errno==(e));} while (0)
int main(void) {
    int m=posix_openpt(O_RDWR|O_NOCTTY), s, p;
    int flags=O_RDWR|O_NOCTTY|O_NONBLOCK|O_CLOEXEC;
    struct {unsigned val, canary;} out={~0u,0x12345678};
    CHECK(m>=0 && grantpt(m)==0);
    CHECK(ioctl(m,TIOCGPTN,&out.val)==0 && out.canary==0x12345678);
    char name[64], want[64];
    snprintf(want,sizeof want,"/dev/pts/%u",out.val);
    CHECK(ptsname_r(m,name,sizeof name)==0 && !strcmp(name,want));
    CHECK(ioctl(m,TIOCGPTLCK,&out.val)==0 && out.val==1 && out.canary==0x12345678);
    FAIL(ioctl(m,TIOCGPTPEER,flags),EIO);
    FAIL(open(name,O_RDWR|O_NOCTTY),EIO);
    FAIL(ioctl(m,TIOCSPTLCK,(void*)1),EFAULT);
    FAIL(ioctl(m,TIOCGPTLCK,(void*)1),EFAULT);
    FAIL(ioctl(m,TIOCGPTN,(void*)1),EFAULT);
    CHECK(ioctl(m,TIOCGPTLCK,&out.val)==0 && out.val==1);
    CHECK(unlockpt(m)==0);
    CHECK(ioctl(m,TIOCGPTLCK,&out.val)==0 && !out.val);
    CHECK((s=open(name,O_RDWR|O_NOCTTY))>=0);
    FAIL(ioctl(s,TIOCGPTN,&out.val),ENOTTY);
    FAIL(ioctl(s,TIOCSPTLCK,&out.val),ENOTTY);
    FAIL(ioctl(s,TIOCGPTLCK,&out.val),ENOTTY);
    FAIL(ioctl(s,TIOCGPTPEER,flags),EIO);
    CHECK((p=ioctl(m,TIOCGPTPEER,flags))>=0 && p!=s);
    CHECK(fcntl(p,F_GETFD)==FD_CLOEXEC);
    CHECK((fcntl(p,F_GETFL)&(O_NONBLOCK|O_ACCMODE))==(O_NONBLOCK|O_RDWR));
    char buf[4];
    int lock=-7;
    CHECK(ioctl(m,TIOCSPTLCK,&lock)==0);
    CHECK(write(p,"ok",2)==2 && read(m,buf,2)==2 && !memcmp(buf,"ok",2));
    CHECK(ioctl(m,TIOCGPTLCK,&out.val)==0 && out.val==1);
    FAIL(ioctl(m,TIOCGPTPEER,flags),EIO);
    CHECK(close(p)==0 && close(s)==0 && close(m)==0);
    CHECK(openpty(&m,&s,NULL,NULL,NULL)==0);
    CHECK(ioctl(m,TIOCGPTLCK,&out.val)==0 && !out.val);
    CHECK(write(s,"x",1)==1 && read(m,buf,1)==1 && buf[0]=='x');
    CHECK(close(s)==0 && close(m)==0);
    puts("unix98 controls ok");
}
'''


class TtyControl(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ttycontrol'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'unix98 controls ok\n'), result)
        return binary, result.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttycontrol', binary, '--', '/ttycontrol'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_controls(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'TtyControl', 'TtyControlFlow', 'TtyControlLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'TtyControl.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for before, after, old, new in (
                ('0x541b', '0x541c', None, None),
                ('if request == 0x802c542a goto settings', 'if request == 0x802c54ff goto settings',
                 'route (lit 0x802c542a)', 'route (lit 0x802c54ff)'),
                ('0x402c542b', '0x402c54ff', '0x402c542b', '0x402c54ff'),
                ('0x402c542c', '0x402c54ff', '0x402c542c', '0x402c54ff'),
                ('0x402c542d', '0x402c54ff', '0x402c542d', '0x402c54ff'),
                ('userOk arg 4 0', 'userOk arg 4 1', 'change := access z', 'change := access one'),
                ('load64 h 32', 'load64 h 24', 'get (lit 0x20)', 'get (lit 0x18)'),
                ('v >= 256', 'v >= 257', 'lt n (lit 0x100)', 'lt n (lit 0x101)'),
                ('0xfffffffffff7f6fc', '0xfffffffffff7f6f8', '0xfffffffffff7f6fc', '0xfffffffffff7f6f8'),
                ('master = 21', 'master = 22', 'sat (lit 0x15)', 'sat (lit 0x16)'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'TtyControl.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'TtyControl.form').write_text(source.replace(before, after))
                    plan = (HERE / 'TtyControlFlow.form').read_text()
                    declaration = 'ArchFlow_ptyIoctl'
                    if old:
                        self.assertEqual(plan.count(old), 1)
                        plan = plan.replace(old, new)
                        declaration = 'TtyControlSafe'
                    (root / 'TtyControlFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module TtyControl [0-9a-f]{64}$',
                                             b'module TtyControl ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
