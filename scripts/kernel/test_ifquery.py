"""Read-only loopback ioctl ABI and repinned proof controls."""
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
#include <arpa/inet.h>
#include <errno.h>
#include <net/if.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define FAIL(cmd,p,e) CHECK(ioctl(fd,cmd,p)==-1 && errno==(e))
static int loop(int family, int guest) {
    int fd = socket(family, SOCK_DGRAM, 0);
    CHECK(fd >= 0);
    struct ifreq r;
    _Static_assert(sizeof r == 40, "native x86-64 ifreq");
    memset(&r, 0x55, sizeof r);
    strcpy(r.ifr_name, "lo");
    CHECK(!ioctl(fd, SIOCGIFINDEX, &r) && r.ifr_ifindex == 1);
    memset(r.ifr_name, 0x55, IFNAMSIZ);
    CHECK(!ioctl(fd, SIOCGIFNAME, &r) && !strcmp(r.ifr_name,"lo"));
    CHECK(!r.ifr_name[15] && r.ifr_name[3] == 0x55 && r.ifr_ifindex == 1);
    CHECK(!ioctl(fd, SIOCGIFFLAGS, &r) && r.ifr_flags == 73);
    CHECK(!ioctl(fd, SIOCGIFMTU, &r) && r.ifr_mtu == 65536);
    CHECK(!ioctl(fd, SIOCGIFHWADDR, &r) && r.ifr_hwaddr.sa_family == 772);
    CHECK(!memcmp(r.ifr_hwaddr.sa_data, (char[6]){0}, 6) && r.ifr_hwaddr.sa_data[6] == 0x55);
    struct sockaddr_in ip = {.sin_family=AF_INET, .sin_addr.s_addr=htonl(INADDR_LOOPBACK)};
    if (family == AF_INET) {
        struct sockaddr_in mask = {.sin_family=AF_INET, .sin_addr.s_addr=htonl(0xff000000)};
        CHECK(!ioctl(fd, SIOCGIFADDR, &r) && !memcmp(&r.ifr_addr,&ip,sizeof ip));
        CHECK(!ioctl(fd, SIOCGIFNETMASK, &r) && !memcmp(&r.ifr_netmask,&mask,sizeof mask));
    } else {
        FAIL(SIOCGIFADDR,&r,ENOTTY);
        FAIL(SIOCGIFNETMASK,&r,ENOTTY);
    }
    r.ifr_ifindex = -1;
    FAIL(SIOCGIFNAME,&r,ENODEV);
    memset(r.ifr_name,'x',IFNAMSIZ);
    FAIL(SIOCGIFINDEX,&r,ENODEV);
    FAIL(0x8900,&r,ENOTTY);
    FAIL(SIOCGIFINDEX,(void *)1,EFAULT);
    FAIL(SIOCGIFCONF,(void *)1,EFAULT);
    struct ifconf c = {0};
    CHECK(!ioctl(fd,SIOCGIFCONF,&c) && c.ifc_len >= 40 && (!guest || c.ifc_len == 40));
    c.ifc_buf = (void *)1;
    c.ifc_len = 39;
    CHECK(!ioctl(fd,SIOCGIFCONF,&c) && !c.ifc_len);
    c.ifc_len = 40;
    FAIL(SIOCGIFCONF,&c,EFAULT);
    struct ifreq rows[2];
    memset(rows,0x55,sizeof rows);
    c.ifc_req = rows;
    c.ifc_len = guest ? 80 : 40;
    CHECK(!ioctl(fd,SIOCGIFCONF,&c) && c.ifc_len == 40);
    struct ifreq expected = {.ifr_name="lo"};
    memcpy(&expected.ifr_addr,&ip,sizeof ip);
    CHECK(!memcmp(rows,&expected,40) && rows[1].ifr_name[0] == 0x55);
    return close(fd);
}
int main(int argc, char **argv) {
    int families[] = {AF_UNIX,AF_INET,AF_NETLINK};
    for (int i=0;i<3;i++) {
        int rc = loop(families[i],argc>1);
        if (rc) return rc;
    }
    puts("loopback queries ok");
    return 0;
}
'''


class IfQuery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        result = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(result, b'loopback queries ok\n')
        return binary, result

    def test_linux(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        run = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                              '--elf', '/probe', binary, '--', '/probe', 'guest'],
                             cwd=self.cwd, capture_output=True, stdin=subprocess.DEVNULL, timeout=45)
        self.assertEqual((run.returncode, run.stdout),
                         (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'), run.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Words', 'IfQuery', 'IfQueryFlow', 'IfQueryLaw'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'IfQuery.form', frame], cwd=self.cwd,
                                  timeout=30, capture_output=True)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for declaration, old, new, plan, change in (
            ('ArchFlow_ifResult', 'store8 arg 0 2', 'store8 arg 0 3', None, None),
            ('IfSingleSafe', 'userOk arg 40 1', 'userOk arg 39 1',
             'user arg (lit 0x28)', 'user arg (lit 0x27)'),
            ('IfConfSafe', 'userOk buf 40 1', 'userOk buf 40 0',
             'user buf (lit 0x28) (lit 0x1)', 'user buf (lit 0x28) (lit 0x0)'),
            ('IfConfSafe', 'n < 40', 'n < 39', 'lt n (lit 0x28)', 'lt n (lit 0x27)'),
            ('IfResultSafe', 'store16 arg 73', 'store16 arg 72', '(lit 0x49)', '(lit 0x48)'),
            ('IfResultSafe', 'v & 0xffffff', 'v & 0xffff',
             'band key (lit 0xffffff)', 'band key (lit 0xffff)'),
            ('IfQuerySafe', '0x891b goto single', '0x891c goto single', '0x891b', '0x891c'),
        ):
            with self.subTest(mutation=new):
                profile.write_bytes(original)
                for name, before, after in (('IfQuery', old, new), ('IfQueryFlow', plan, change)):
                    source = (HERE / (name + '.form')).read_text()
                    if before:
                        self.assertEqual(source.count(before), 1)
                        source = source.replace(before, after)
                    (self.cwd / (name + '.form')).write_text(source)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                updated, count = re.subn(rb'(?m)^module IfQuery [0-9a-f]{64}$',
                                         b'module IfQuery ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
