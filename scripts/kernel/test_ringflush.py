"""Compare ordinary ring FSYNC, then check snapshot boundaries across KVM boots."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_ringio import KERNEL, PROBE

# Reuse the scalar SQ publisher and CQ validation, injecting flags before release.
SOURCE = PROBE.partition('int main(void)')[0].replace(
    'static int fd;', 'static int fd; static unsigned flags;').replace(
    '.opcode=op,', '.opcode=op,.fsync_flags=flags,') + r'''
int main(int argc, char **argv) {
#ifdef GUEST
    REQUIRE(!chdir("/persist"));
    if(argc == 2) {
        char b[5];
        int f=open("saved",O_RDONLY);
        REQUIRE(f>=0 && read(f,b,sizeof b)==4 && !memcmp(b,"keep",4));
        REQUIRE(open("late",O_RDONLY)==-1 && errno==ENOENT);
        return 0;
    }
#endif
    fd=syscall(425,4,&p);
    REQUIRE(fd>=0 && (p.features & 1));
    ring=mmap(NULL,4096,3,MAP_SHARED,fd,0);
    sq=mmap(NULL,4096,3,MAP_SHARED,fd,IORING_OFF_SQES);
    REQUIRE(ring!=MAP_FAILED && sq!=MAP_FAILED);
    int f=open("saved",O_CREAT|O_EXCL|O_RDWR,0600);
    REQUIRE(f>=0 && write(f,"keep",4)==4);
    REQUIRE(submit(3,f,NULL,0,0)==0);
    int g=open("late",O_CREAT|O_EXCL|O_RDWR,0600);
    REQUIRE(g>=0 && write(g,"lose",4)==4);
    REQUIRE(submit(0,-1,NULL,0,0)==0);
    flags=2;
    REQUIRE(submit(3,g,NULL,0,0)==-EINVAL);
    flags=0;
    REQUIRE(submit(3,g,(void *)1,0,0)==-EINVAL);
#ifdef GUEST
    REQUIRE(submit(3,g,NULL,1,0)==-EINVAL);
    REQUIRE(submit(3,g,NULL,0,1)==-EINVAL);
#endif
    _exit(7);
}
'''


class RingFlush(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def build(self, guest=False):
        binary = self.root / 'flush'
        subprocess.run(['cc', '-O2', '-x', 'c', '-DGUEST' if guest else '-UGUEST',
                        '-', '-o', binary], input=SOURCE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        result = subprocess.run([self.build()], cwd=self.root, capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 7, result)

    def test_volume(self):
        volume = self.root / 'volume'
        volume.mkdir(mode=0o700)
        cmd = [KERNEL, '--kvm', '--report', '--memory', '512', '--volume', volume,
               '--elf', '/flush', self.build(True), '--', '/flush']
        for args, status in [([], 7), (['verify'], 0)]:
            result = subprocess.run(cmd + args, cwd=self.root, stdin=subprocess.DEVNULL,
                                    capture_output=True, timeout=60)
            self.assertEqual(result.returncode, status, result)
            self.assertIn(f'Form Kernel: exit {status:#x} '.encode(), result.stdout)


if __name__ == '__main__':
    unittest.main()
