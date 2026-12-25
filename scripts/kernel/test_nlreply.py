"""Read-only rtnetlink loopback comparison and repinned guard counterexamples."""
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
#include <errno.h>
#include <linux/rtnetlink.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr,"line %d errno %d\n",__LINE__,errno); return 1; } } while (0)
#define SA(p) ((struct sockaddr *)(p))
static struct sockaddr_nl kernel = { .nl_family = AF_NETLINK };
static uint32_t reply[16384];
static uint32_t seq = 0x81357900, port;
static int guest, fd;
static const char zero[8];
static const unsigned char loop[] = {127,0,0,1};

static int attr(struct rtattr *a, const void *p, int n) {
    return a && RTA_PAYLOAD(a) == n && !memcmp(RTA_DATA(a),p,n);
}

static int record(struct nlmsghdr *r, int link, int *found) {
    struct rtattr *a, *v[17] = {0};
    int len;
    CHECK(r->nlmsg_len >= (link ? 32 : 24));
    struct ifinfomsg *i = NLMSG_DATA(r);
    struct ifaddrmsg *j = NLMSG_DATA(r);
    if (link) {
        if (i->ifi_index != 1) return guest;
        a = IFLA_RTA(i); len = IFLA_PAYLOAD(r);
    } else {
        if (j->ifa_index != 1 || j->ifa_family != AF_INET) return guest;
        a = IFA_RTA(j); len = IFA_PAYLOAD(r);
    }
    for (; RTA_OK(a,len); a = RTA_NEXT(a,len)) {
        if (guest) {
            CHECK(RTA_ALIGN(a->rta_len) <= len);
            CHECK(!memcmp((char *)a + a->rta_len,zero,RTA_ALIGN(a->rta_len)-a->rta_len));
        }
        if (a->rta_type <= 16) v[a->rta_type] = a;
    }
    CHECK(!len);
    if (link) {
        CHECK(i->ifi_type == 772 && (i->ifi_flags & 0x10049) == 0x10049);
        if (guest) CHECK(r->nlmsg_len == 100 && i->ifi_flags == 0x10049 &&
                         !i->ifi_family && !i->__ifi_pad && !i->ifi_change);
        CHECK(attr(v[IFLA_IFNAME],"lo",3) && attr(v[IFLA_MTU],&(uint32_t){65536},4));
        /* Linux's AF_INET6-specific link dump can omit L2 attributes. */
        if (!guest && i->ifi_family == AF_INET6) { ++*found; return 0; }
        CHECK(attr(v[IFLA_ADDRESS],zero,6) && attr(v[IFLA_BROADCAST],zero,6));
        CHECK(attr(v[IFLA_TXQLEN],&(uint32_t){1000},4));
        CHECK(attr(v[IFLA_OPERSTATE],zero,1) && attr(v[IFLA_QDISC],"noqueue",8));
    } else {
        if (!attr(v[IFA_LOCAL],loop,4)) return guest;
        CHECK(j->ifa_prefixlen == 8 && j->ifa_scope == RT_SCOPE_HOST && (j->ifa_flags & IFA_F_PERMANENT));
        if (guest) CHECK(r->nlmsg_len == 48 && j->ifa_flags == IFA_F_PERMANENT);
        CHECK(attr(v[IFA_ADDRESS],loop,4) && attr(v[IFA_LABEL],"lo",3));
    }
    ++*found;
    return 0;
}

static int dump(int link, int family, int len, int count, int mask) {
    uint32_t req[64] = {len, link ? 0x3010012 : 0x3010016, ++seq, 0, family};
    if (len == 40) { req[8] = 0x1d0008; req[9] = mask; }
    if (len == 20) req[4] |= 0xabc00000;  /* ignored rtgenmsg padding */
    CHECK(sendto(fd,req,count,0,SA(&kernel),sizeof kernel) == count);
    int done = 0, found = 0, packets = 0;
    while (!done) {
        struct sockaddr_nl src;
        socklen_t n = sizeof src;
        int bytes = recvfrom(fd,reply,sizeof reply,0,SA(&src),&n);
        CHECK(++packets <= 256 && bytes > 0 && n == sizeof src && src.nl_family == AF_NETLINK && !src.nl_pid && !src.nl_groups);
        for (struct nlmsghdr *r = (void *)reply; NLMSG_OK(r,bytes); r = NLMSG_NEXT(r,bytes)) {
            CHECK(!done && r->nlmsg_seq == seq && r->nlmsg_pid == port && (r->nlmsg_flags & NLM_F_MULTI));
            if (guest) CHECK(r->nlmsg_flags == NLM_F_MULTI && r->nlmsg_len == bytes);
            if (r->nlmsg_type == NLMSG_DONE) {
                CHECK(r->nlmsg_len == 20 && !memcmp(NLMSG_DATA(r),zero,4));
                done = 1;
            } else {
                CHECK(r->nlmsg_type == (link ? RTM_NEWLINK : RTM_NEWADDR));
                CHECK(!record(r,link,&found));
            }
        }
        CHECK(!bytes);
    }
    CHECK(found == (link || family != AF_INET6));
    if (guest) CHECK(packets == 1 + found);
    return 0;
}

static int refuse(void) {
    uint32_t r[64] = {40, 0x3010012, 0, 0, 0, 0, 0, 0, 0x1d0008, 9};
#define FAIL(n,e) CHECK(sendto(fd,r,n,0,SA(&kernel),sizeof kernel) == -1 && errno == e)
    FAIL(16,EINVAL);
    FAIL(17,EINVAL);
    r[9] = 2; FAIL(40,EOPNOTSUPP);
    r[9] = 1; r[8] = 0x1d0004; FAIL(40,EOPNOTSUPP);
    r[0] = 32; r[5] = 1; FAIL(32,EOPNOTSUPP);
    r[5] = 0; r[1] = 0x3050012; FAIL(32,EOPNOTSUPP);
    r[0] = 24; r[1] = 0x3010016; r[4] = 17; FAIL(24,EOPNOTSUPP);
    r[4] = 0; r[6] = 24; r[7] = 0x3010016; FAIL(48,EOPNOTSUPP);
    r[6] = r[7] = r[8] = r[9] = 0; r[63] = 0x80000000; FAIL(256,EOPNOTSUPP);
    CHECK(sendto(fd,(void *)1,24,0,SA(&kernel),sizeof kernel) == -1 && errno == EFAULT);
    return 0;
}

int main(int argc, char **argv) {
    guest = argc > 1;
    fd = socket(AF_NETLINK,SOCK_RAW,NETLINK_ROUTE);
    struct sockaddr_nl local = { .nl_family = AF_NETLINK };
    socklen_t n = sizeof local;
    CHECK(fd >= 0 && !bind(fd,SA(&local),n) && !getsockname(fd,SA(&local),&n));
    CHECK(n == sizeof local && local.nl_pid);
    port = local.nl_pid;
    if (guest) CHECK(!refuse());
    CHECK(!dump(1,0,20,20,0));
    CHECK(!dump(0,0,20,20,0));
    CHECK(!dump(1,0,32,32,0));
    CHECK(!dump(1,2,40,40,1));
    CHECK(!dump(1,17,40,40,8));
    CHECK(!dump(1,10,40,40,9));
    CHECK(!dump(0,2,24,152,0));
    CHECK(!dump(0,10,24,24,0));
    CHECK(!dump(0,0,24,256,0));
    CHECK(!close(fd));
    puts("lo: link, IPv4 and multipart completion ok");
    return 0;
}
'''


class NlReply(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def reference(self):
        binary = self.cwd / 'nlreply'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        out = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(out, b'lo: link, IPv4 and multipart completion ok\n')
        return binary, out

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, out = self.reference()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                p = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/nlreply', binary, '--', '/nlreply', 'guest'],
                                   cwd=self.cwd, capture_output=True, timeout=45)
                self.assertEqual((p.returncode, p.stdout),
                                 (0, b'Form Kernel: x86_64\n' + out +
                                  b'\nForm Kernel: exit 0x0 \n'), p.stderr)

    def test_repinned_counterexamples(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        module = self.cwd / 'NlReply.form'
        flow = self.cwd / 'NlReplyFlow.form'
        original, code, plan = (p.read_bytes() for p in (profile, module, flow))
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', module.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        # Mutate both implementation and matching CPS, leaving only the
        # independent law to distinguish them. Also exercise exact flow alone.
        cases = [
            ('ArchFlow_nlPublish', b'0x10049', b'0x10048', None, None),
            ('ArchFlow_nlReject', b'store32 p 0xffffffea 16', b'store32 p 0xffffffeb 16', None, None),
            ('NlrVerdictChecked', b'load64 h 424', b'load64 h 432',
             b'read64 h (lit 0x1a8)', b'read64 h (lit 0x1b0)'),
            ('NlrErrorChecked', b'store64 h len 24', b'store64 h len 32',
             b'write64 h (lit 0x18) len', b'write64 h (lit 0x20) len'),
            ('NlrQueryChecked', b'count > 256', b'count > 257',
             b'(lit 0x100) count', b'(lit 0x101) count'),
            ('NlrQueryChecked', b'userOk buf count 0', b'userOk buf count 1',
             b'check buf count z', b'check buf count (lit 0x1)'),
            ('NlrQueryChecked', b'n > count', b'n > 256',
             b'lt count n invalid', b'lt (lit 0x100) n invalid'),
            ('NlrShapeChecked', b'0x3010012', b'0x3010010', b'0x3010012', b'0x3010010'),
            ('NlrShapeChecked', b'0x1d0008', b'0x1c0008', b'0x1d0008', b'0x1c0008'),
            ('NlrShapeChecked', b'load32 buf 36', b'load32 buf 40',
             b'read32 buf (lit 0x24)', b'read32 buf (lit 0x28)'),
            ('NlrPaddingChecked', b'i = i + 1', b'i = i + 2',
             b'plus i (lit 0x1)', b'plus i (lit 0x2)'),
            ('NlrPaddingChecked', b'x != 0 goto unsupported', b'x != 1 goto unsupported',
             b'eq x z (scan', b'eq x (lit 0x1) (scan'),
            ('NlrPublishChecked', b'kZero d 20', b'kZero d 16',
             b'clear d (lit 0x14)', b'clear d (lit 0x10)'),
            ('NlrPublishChecked', b'store64 h size 24', b'store64 h size 32',
             b'store h (lit 0x18) size', b'store h (lit 0x20) size'),
            ('NlrPublishChecked', b'store64 h 1 56', b'store64 h 0 56',
             b'store h (lit 0x38) (lit 0x1)', b'store h (lit 0x38) z'),
        ]
        for name, before, after, old, new in cases:
            with self.subTest(mutation=after):
                self.assertEqual(code.count(before), 1)
                module.write_bytes(code.replace(before, after))
                if old:
                    self.assertEqual(plan.count(old), 1)
                flow.write_bytes(plan.replace(old, new) if old else plan)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module NlReply [0-9a-f]{64}$',
                                         b'module NlReply ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {name} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
