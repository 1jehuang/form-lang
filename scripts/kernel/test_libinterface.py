"""Read-only glibc discovery. Run native: python3 test_libinterface.py LibInterface.test_native"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
EXPECTED = b'lo 1 UP LOOPBACK AF_PACKET 127.0.0.1/8\n'
PROBE = r'''
#include <arpa/inet.h>
#include <ifaddrs.h>
#include <net/if.h>
#include <netpacket/packet.h>
#include <stdio.h>
#include <string.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr, "failed: %s\n", #x); return 1; } } while (0)

int main(int argc, char **argv) {
    CHECK(argc == 2);
    int guest = !strcmp(argv[1], "guest");
    CHECK(guest || !strcmp(argv[1], "native"));
    unsigned index = if_nametoindex("lo");
    CHECK(index == 1);
    char name[IF_NAMESIZE];
    CHECK(if_indextoname(index, name) == name && !strcmp(name, "lo"));
    struct if_nameindex *names = if_nameindex();
    CHECK(names);
    int links = 0;
    for (struct if_nameindex *p = names; p->if_index || p->if_name; ++p) {
        CHECK(p->if_index && p->if_name);
        if (strcmp(p->if_name, name)) {
            CHECK(!guest && p->if_index != index);
            continue;
        }
        CHECK(p->if_index == index);
        ++links;
    }
    if_freenameindex(names);
    CHECK(links == 1);

    // Only native Linux may have additional interfaces or addresses.
    struct ifaddrs *list = NULL;
    CHECK(getifaddrs(&list) == 0);
    int packet = 0, ipv4 = 0;
    for (struct ifaddrs *p = list; p; p = p->ifa_next) {
        CHECK(p->ifa_name);
        if (strcmp(p->ifa_name, name)) {
            CHECK(!guest);
            continue;
        }
        CHECK(p->ifa_addr);
        CHECK((p->ifa_flags & (IFF_UP | IFF_LOOPBACK)) == (IFF_UP | IFF_LOOPBACK));
        if (p->ifa_addr->sa_family == AF_PACKET) {
            const struct sockaddr_ll *link = (const struct sockaddr_ll *)p->ifa_addr;
            CHECK(link->sll_ifindex == (int)index);
            ++packet;
        } else if (p->ifa_addr->sa_family == AF_INET) {
            const struct sockaddr_in *addr = (const struct sockaddr_in *)p->ifa_addr;
            if (!guest && ntohl(addr->sin_addr.s_addr) != INADDR_LOOPBACK) continue;
            CHECK(ntohl(addr->sin_addr.s_addr) == 0x7f000001u);
            CHECK(p->ifa_netmask && p->ifa_netmask->sa_family == AF_INET);
            const struct sockaddr_in *mask = (const struct sockaddr_in *)p->ifa_netmask;
            CHECK(ntohl(mask->sin_addr.s_addr) == 0xff000000u);
            ++ipv4;
        } else {
            CHECK(!guest);
        }
    }
    freeifaddrs(list);
    CHECK(packet == 1 && ipv4 == 1);
    printf("%s %u UP LOOPBACK AF_PACKET 127.0.0.1/8\n", name, index);
    return 0;
}
'''


class LibInterface(unittest.TestCase):
    def native(self, source=PROBE):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.binary = self.cwd / 'libinterface'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', self.binary],
                       cwd=self.cwd, input=source.encode(), check=True, timeout=30)
        return subprocess.run([self.binary, 'native'], cwd=self.cwd, env={},
                              stdin=subprocess.DEVNULL, capture_output=True, timeout=10)

    def test_native(self):
        result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, EXPECTED), result.stderr)
        for old, wrong in [('index == 1', 'index == 2'), ('0x7f000001u', '0x7f000002u')]:
            with self.subTest(wrong=wrong):
                result = self.native(PROBE.replace(old, wrong))
                self.assertEqual((result.returncode, result.stdout), (1, b''), result.stderr)
                self.assertIn(wrong.encode(), result.stderr)

    def test_linux_abi(self):
        import test_machine
        native = self.native()
        self.assertEqual((native.returncode, native.stdout), (0, EXPECTED), native.stderr)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                self.args = [KERNEL, backend, '--report', '--memory', '256']
                test_machine.FormApplications.elf(self, '/libinterface', self.binary)
                result = subprocess.run([*self.args, '--', '/libinterface', 'guest'], cwd=self.cwd,
                                        stdin=subprocess.DEVNULL, capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
