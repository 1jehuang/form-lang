"""Guest proc system snapshots, native ABI oracle and repinned flow mutations."""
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
#include <sys/mman.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/sysinfo.h>
#include <sys/utsname.h>
#include <unistd.h>

#define CHECK(e) do { if (!(e)) return __LINE__; } while (0)
static char buf[16384];
static int snapshot(const char *path) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 0;
    size_t n = 0;
    for (;;) {
        if (n + 37 >= sizeof buf) return 0;
        ssize_t r = read(fd, buf+n, 37);
        if (r < 0) return 0;
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    return n && buf[n-1] == '\n' && strlen(buf) == n && close(fd) == 0;
}
static int line(const char *path, const char *value) {
    return snapshot(path) && strlen(buf) == strlen(value)+1 && !memcmp(buf,value,strlen(value));
}
static int stamp(char **p, char end, unsigned long *seconds) {
    char *q;
    if (**p < '0' || **p > '9') return 0;
    *seconds = strtoul(*p,&q,10);
    if (*q != '.' || q[1] < '0' || q[1] > '9' || q[2] < '0' || q[2] > '9' || q[3] != end)
        return 0;
    *seconds = *seconds * 100 + (q[1]-'0')*10 + q[2]-'0';
    *p = q+4;
    return 1;
}
/* Exercise the two userOk clients at the last byte of a grant. Linux
   need not leave the writable prefix alone on an EFAULT. */
static int boundaries(const struct utsname *expected) {
    const size_t page = 4096, size = sizeof *expected;
    CHECK(size == 390);
    char *m = mmap(NULL, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    CHECK(m != MAP_FAILED);
    char *end = m + page;
    char *p = end - size;
    p[-1] = 'a';
    end[0] = 'b';
    CHECK(!mprotect(end, page, PROT_READ));
    CHECK(!uname((struct utsname *)p) && !memcmp(p, expected, size));
    CHECK(p[-1] == 'a' && end[0] == 'b');
    errno = 0;
    CHECK(uname((struct utsname *)(p+1)) == -1 && errno == EFAULT);
    CHECK(end[0] == 'b');
    CHECK(!mprotect(end, page, PROT_READ|PROT_WRITE));
    CHECK(!uname((struct utsname *)(p+1)) && !memcmp(p+1, expected, size));

    static const char path[] = "/proc/version";
    p = end - sizeof path;
    memcpy(p, path, sizeof path);
    CHECK(!mprotect(end, page, PROT_NONE));
    int fd = open(p, O_RDONLY);
    CHECK(fd >= 0 && !close(fd));  /* NUL on the last permitted byte */
    memcpy(p+1, path, sizeof path - 1);
    errno = 0;
    CHECK(open(p+1, O_RDONLY) == -1 && errno == EFAULT);
    CHECK(!mprotect(end, page, PROT_READ|PROT_WRITE));
    *end = 0;
    fd = open(p+1, O_RDONLY);
    CHECK(fd >= 0 && !close(fd));
    CHECK(!munmap(m, 2*page));
    return 0;
}
int main(int argc, char **argv) {
    struct utsname u;
    struct sysinfo before, after;
    unsigned long total, free_k, avail, age, idle;
    char *p;
    CHECK(!uname(&u));
    int error = boundaries(&u);
    if (error) return error;
    CHECK(line("/proc/sys/kernel/hostname",u.nodename));
    CHECK(line("/proc/sys/kernel/ostype",u.sysname));
    CHECK(line("/proc/sys/kernel/osrelease",u.release));
    CHECK(line("/proc/sys/kernel/domainname",u.domainname));
    CHECK(snapshot("/proc/version"));
    CHECK(!strncmp(buf,u.sysname,strlen(u.sysname)) && strstr(buf," version ") &&
          strstr(buf,u.release) && strstr(buf,u.version));
    CHECK(snapshot("/proc/sys/kernel/pid_max"));
    unsigned long limit = strtoul(buf,&p,10);
    CHECK(!strcmp(p,"\n") && limit > (unsigned long)getpid());
    if (argc > 1) CHECK(limit == 2147483648UL);
    CHECK(!sysinfo(&before) && snapshot("/proc/meminfo") && !sysinfo(&after));
    int used = 0;
    CHECK(sscanf(buf,"MemTotal: %lu kB\nMemFree: %lu kB\nMemAvailable: %lu kB%n",
                 &total,&free_k,&avail,&used) == 3 && used && buf[used] == '\n');
    CHECK(total == after.totalram * after.mem_unit / 1024 && free_k <= total && avail <= total);
    if (argc > 1) CHECK(free_k == avail && before.freeram/1024 >= free_k && after.freeram/1024 <= free_k);
    CHECK(!sysinfo(&before) && snapshot("/proc/uptime") && !sysinfo(&after));
    p = buf;
    CHECK(stamp(&p,' ',&age) && stamp(&p,'\n',&idle) && !*p);
    CHECK(age/100 + 1 >= (unsigned long)before.uptime && age/100 <= (unsigned long)after.uptime);
    if (argc > 1) {
        unsigned long later, rest;
        CHECK(idle <= age);
        /* A lone blocked guest forces PIT ticks at the scheduler HLT. */
        CHECK(!usleep(50000) && snapshot("/proc/uptime"));
        p = buf;
        CHECK(stamp(&p,' ',&later) && stamp(&p,'\n',&rest) && !*p);
        CHECK(later > age && rest > idle && rest <= later);
    }
    puts("proc system ok");
    return 0;
}
'''


class ProcSystem(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'procsystem'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'proc system ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/procsystem', binary, '--', '/procsystem', 'guest'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for peer in HERE.glob('*.form'):
            shutil.copyfile(peer, self.cwd / peer.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcSystem.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, declaration, pair in (
            ('x = bytes >> 10', 'x = bytes >> 9', 'ProcSystemSnapshot',
             ('shr bytes (lit 0xa)', 'shr bytes (lit 0x9)')),
            ('if x >= 10 goto digits', 'if x >= 9 goto digits', 'ProcSystemSnapshot',
             ('lt x (lit 0xa)', 'lt x (lit 0x9)')),
            ('x = x - 1', 'x = x - 2', 'ProcSystemSnapshot',
             ('sat ticks (lit 0x1)', 'sat ticks (lit 0x2)')),
            ('if p < y goto fail', 'if p >= y goto fail', 'ProcSystemSnapshot',
             ('lt (mul n age) i fail\n        (time out age (check (space (time out i finish))))',
              'lt (mul n age) i (time out age (check (space (time out i finish)))) fail')),
            ('psKiB out p y\nreturn ok', 'psKiB out p x\nreturn ok', 'ProcSystemSnapshot',
             ('kib out avail a ret', 'kib out avail m ret')),
            ('finish:\nif ok == 0 goto fail', 'finish:\nif ok == 1 goto fail', 'ProcSystemSnapshot',
             ('check (byte out (lit 0xa) ret);',
              'fun (v : V) => eq v (lit 0x1) fail (byte out (lit 0xa) ret);')),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'ProcSystem.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'ProcSystem.form').write_text(source.replace(before, after))
                plan = (HERE / 'ProcSystemFlow.form').read_text()
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                (self.cwd / 'ProcSystemFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ProcSystem [0-9a-f]{64}$',
                                         b'module ProcSystem ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
