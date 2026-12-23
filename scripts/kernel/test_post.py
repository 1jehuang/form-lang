"""AF_UNIX datagram namespace, stale identities, autobind and coordinated plan mutations."""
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
#include <stddef.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#define OK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define NO(x,e) do { errno = 0; OK((x) == -1 && errno == (e)); } while (0)
#define SA(a) ((struct sockaddr *)&(a))
static int datagram(void) { return socket(AF_UNIX, SOCK_DGRAM|SOCK_NONBLOCK, 0); }
int main(void) {
    struct sockaddr_un a = {.sun_family = AF_UNIX}, b = a, out;
    int base = offsetof(struct sockaddr_un, sun_path);
    int len = base + 1 + snprintf(a.sun_path+1, 80, "form-%d", getpid());
    memcpy(&b, &a, sizeof b);
    a.sun_path[len-base+1] = 'a'; b.sun_path[len-base+1] = 'b';
    len += 3; /* after an internal NUL, and including the last NUL */
    int server = datagram(), client = datagram(), other = datagram(), alias;
    OK(server >= 0 && client >= 0 && other >= 0);
    OK(!bind(server,SA(a),len));
    NO(bind(other,SA(a),len),EADDRINUSE);
    OK(!bind(other,SA(b),len));
    int stream = socket(AF_UNIX,SOCK_STREAM,0);
    OK(stream>=0 && !bind(stream,SA(a),len));
    NO(connect(client,SA(a),len-1),ECONNREFUSED);
    NO(getpeername(client,SA(out),&(socklen_t){sizeof out}),ENOTCONN);
    OK(!connect(client,SA(a),len));
    socklen_t n = 5;
    memset(&out,'x',sizeof out);
    OK(!getpeername(client,SA(out),&n));
    OK(n == len && !memcmp(&out,&a,5) && ((char*)&out)[5]=='x');
    n = 0;
    OK(!getsockname(server,SA(out),&n) && n == len);
    char c;
    OK(send(client,"a",1,0)==1 && recv(server,&c,1,0)==1 && c=='a');
    OK(sendto(client,"b",1,0,SA(b),len)==1 && recv(other,&c,1,0)==1 && c=='b');
    alias = dup(server);
    OK(alias >= 0 && !close(server) && send(client,"gone",4,0)==4 && !close(alias));
    server = datagram();
    OK(server>=0 && !bind(server,SA(a),len));
    NO(send(client,"x",1,MSG_NOSIGNAL),ECONNREFUSED);
    NO(send(client,"y",1,MSG_NOSIGNAL),ENOTCONN);
    NO(recv(server,&c,1,0),EAGAIN);
    OK(!connect(client,SA(a),len) && send(client,"z",1,0)==1);
    OK(recv(server,&c,1,0)==1 && c=='z');
    struct sockaddr_un none = {.sun_family=AF_UNSPEC};
    OK(!connect(client,SA(none),base));
    NO(send(client,"z",1,MSG_NOSIGNAL),ENOTCONN);
    OK(!close(stream) && !close(server) && !close(client) && !close(other));
    a.sun_family=AF_UNIX;
    for(int i=0;i<72;i++) {
        int s = datagram();
        OK(s>=0 && !bind(s,SA(a),base));
        n = sizeof out;
        OK(!getsockname(s,SA(out),&n) && n==base+6 && out.sun_family==AF_UNIX && !out.sun_path[0]);
        for(int j=1;j<6;j++) OK(out.sun_path[j] && strchr("0123456789abcdef",out.sun_path[j]));
        OK(!close(s));
    }
    puts("datagram paths, generations and autobind ok");
    return 0;
}
"""


class Post(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'post'
        subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        exe = self.probe()
        result = subprocess.run([exe], cwd=exe.parent, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'datagram paths, generations and autobind ok\n'),
                         result.stderr)
        return exe, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                r = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/post', exe, '--', '/post', 'guest'],
                                   cwd=exe.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=45)
                self.assertEqual((r.returncode, r.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output + b'\nForm Kernel: exit 0x0 \n'),
                                 r.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Post', 'PostFlow', 'PostLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Post.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('PostPaired', 'if current != id goto stale', 'if current != current goto stale',
                 'eq current5 id4', 'eq current5 current5'),
                ('PostReclaim', 'store64 s 0 32\nstore64 s 0\n', 'store64 s 0 24\nstore64 s 0\n',
                 'write64 s2 (lit 0x20)', 'write64 s2 (lit 0x18)'),
                ('PostPublish', 'store64 s id 16', 'store64 s p 16',
                 'write64 s (lit 0x10) id', 'write64 s (lit 0x10) p'),
                ('PostCopy', 'call kCopy buf name len', 'call kCopy buf name n',
                 'kCopy buf name len', 'kCopy buf name n'),
                ('PostResolve', 'if n < 3 goto invalid', 'if n < 2 goto invalid',
                 'lt n (lit 0x3)', 'lt n (lit 0x2)'),
                ('PostFound', 'if v == 0 goto missing', 'if v == 1 goto missing',
                 'eq v15 (lit 0x0)', 'eq v15 (lit 0x1)'),
                ('PostMatch', 'test = call unixSame lp buf n', 'test = call unixSame lp lp n',
                 'unixSame (plus p (lit 0x110)) buf n', 'unixSame (plus p (lit 0x110)) (plus p (lit 0x110)) n'),
                # The high half also contains valid peer pointers, not just errors.
                ('PostConnect', 'if p > 0xffffffffffffefff goto error',
                 'if p > 0x7fffffffffffffff goto error',
                 'lt (lit 0xffffffffffffefff) p14', 'lt (lit 0x7fffffffffffffff) p14'),
                ('PostConnect', 'if id != v goto denied', 'if id != id goto denied',
                 'eq id20 v19', 'eq id20 id20'),
                ('PostCreate', 'if rc >= 256 goto failed', 'if rc >= 257 goto failed',
                 'lt rc26 (lit 0x100)', 'lt rc26 (lit 0x101)'),
                ('PostCreate', 'if id == 0xffffffffffffffff goto full', 'if id == 0xfffffffffffffffe goto full',
                 'eq id21 (lit 0xffffffffffffffff)', 'eq id21 (lit 0xfffffffffffffffe)'),
                ('PostNibble', 'digit = digit + 39', 'digit = digit + 38',
                 'plus (band value (lit 0xf)) (lit 0x27)', 'plus (band value (lit 0xf)) (lit 0x26)'),
                ('PostUnique', 'if test == 0 goto bind', 'if test == 1 goto bind',
                 'eq test21 (lit 0x0)', 'eq test21 (lit 0x1)'),
            ):
                with self.subTest(law=law, old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Post.form', old, new), ('PostFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Post [0-9a-f]{64}$',
                                             b'module Post ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
