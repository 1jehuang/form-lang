"""Named AF_UNIX stream recvmsg with requests larger than 64 KiB."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <errno.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
enum { CAP = 256*1024+17 };
static unsigned char buf[CAP], payload[4093];
int main(void) {
    struct sockaddr_un addr = {.sun_family=AF_UNIX, .sun_path="prefix.sock"};
    int listener=socket(AF_UNIX,SOCK_STREAM,0), tx=socket(AF_UNIX,SOCK_STREAM,0);
    CHECK(listener>=0 && tx>=0);
    CHECK(!bind(listener,(struct sockaddr *)&addr,sizeof addr) && !listen(listener,1));
    CHECK(!connect(tx,(struct sockaddr *)&addr,sizeof addr));
    int rx=accept(listener,NULL,NULL);
    CHECK(rx>=0 && !close(listener));
    // Single wide entry, short first entry, then a boundary inside the second entry.
    const size_t splits[]={0,7,65535,65536,65537};
    for (size_t k=0;k<sizeof splits/sizeof *splits;k++) {
        size_t cut=splits[k];
        struct iovec v[]={{buf,cut},{buf+cut,0},{buf+cut,CAP-cut}};
        struct msghdr msg={.msg_iov=cut?v:v+2,.msg_iovlen=cut?3:1};
        size_t len=sizeof payload-31*k;
        for (size_t i=0;i<len;i++) payload[i]=(i*73+i/251+k*17)%255;
        CHECK(write(tx,payload,len)==(ssize_t)len);
        if (!k) {
            v[2].iov_base=(void *)1;
            CHECK(recvmsg(rx,&msg,MSG_DONTWAIT)==-1 && errno==EFAULT);
            v[2].iov_base=buf;
        }
        size_t off=0;
        int peek=MSG_PEEK;
        while (off<len) {
            memset(buf,255,CAP);
            ssize_t n=recvmsg(rx,&msg,MSG_DONTWAIT|peek);
            CHECK(n>0 && (size_t)n<=len-off);
            CHECK(!memcmp(buf,payload+off,n));
            for (size_t i=n;i<CAP;i++) CHECK(buf[i]==255);
            if (!peek) off+=n;
            peek=0;
        }
        CHECK(recvmsg(rx,&msg,MSG_DONTWAIT)==-1 && errno==EAGAIN);
    }
    CHECK(!close(tx));
    struct iovec wide={buf,CAP};
    struct msghdr end={.msg_iov=&wide,.msg_iovlen=1};
    CHECK(recvmsg(rx,&end,MSG_DONTWAIT)==0 && !close(rx));
    puts("wide stream fault peek prefix eof");
    return 0;
}
'''


class StreamPrefix(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'stream-prefix'
        subprocess.run(['cc', '-m64', '-static', '-O2', '-x', 'c', '-', '-o', binary],
                       cwd=tmp.name, env=dict(os.environ, TMPDIR=tmp.name),
                       input=PROBE.encode(), check=True, timeout=30)
        result = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'wide stream fault peek prefix eof\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/stream-prefix', binary, '--', '/stream-prefix'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
