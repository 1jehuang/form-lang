"""AF_UNIX datagram names and guarded pathname resolution."""
import subprocess
import unittest

import test_unixnames as names

PROBE = names.PROBE.split('int main(void)')[0].replace('SOCK_STREAM', 'SOCK_DGRAM') + r'''
int main(void) {
    struct sockaddr_un path = {.sun_family = AF_UNIX, .sun_path = "post.sock"};
    struct sockaddr_un moved = {.sun_family = AF_UNIX, .sun_path = "post.new"};
    struct sockaddr_un key = {.sun_family = AF_UNIX};
    memcpy(key.sun_path + 1, "form-post", 9);
    int pid = getpid();
    memcpy(key.sun_path + 10, &pid, sizeof pid);
    key.sun_path[20] = 'z';
    int a = endpoint(), b = endpoint(), c = endpoint();
    CHECK(a >= 0 && b >= 0 && c >= 0);
    CHECK(name_is(a, 0, &path, 2, 110));
    ERROR(connect(a, SA(&path), sizeof path), ENOENT);
    CHECK(bind(a, SA(&key), 23) == 0);
    ERROR(bind(c, SA(&key), 23), EADDRINUSE);
    CHECK(name_is(a, 0, &key, 23, 110));
    CHECK(bind(b, SA(&path), sizeof path) == 0);
    ERROR(bind(c, SA(&path), sizeof path), EADDRINUSE);
    CHECK(connect(b, SA(&key), 23) == 0);
    CHECK(name_is(b, 1, &key, 23, 110));
    CHECK(rename(path.sun_path, moved.sun_path) == 0);
    ERROR(connect(a, SA(&path), sizeof path), ENOENT);
    CHECK(connect(a, SA(&moved), sizeof moved) == 0);
    unsigned n = strlen(path.sun_path) + 3;
    CHECK(name_is(a, 1, &path, n, 5));
    CHECK(unlink(moved.sun_path) == 0);
    ERROR(connect(c, SA(&moved), sizeof moved), ENOENT);
    CHECK(name_is(a, 1, &path, n, 110));
    CHECK(name_is(b, 0, &path, n, 110));
    CHECK(close(c) == 0 && close(b) == 0 && close(a) == 0);
    puts("post addresses ok");
    return 0;
}
'''


class PostAddress(unittest.TestCase):
    scratch = names.UnixNames.scratch
    check_mutations = names.UnixNames.check_mutations

    def native(self):
        root = self.scratch()
        binary = root / 'postaddress'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       check=True, timeout=30)
        result = subprocess.run([binary], cwd=root, capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout), (0, b'post addresses ok\n'), result.stderr)
        return root, binary, result.stdout

    def test_linux_abi(self):
        root, binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([names.KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/postaddress', binary, '--', '/postaddress', 'guest'],
                                        cwd=root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_post(self):
        self.check_mutations((
            ('loopCall_create', 'if a == 1 goto datagramLocal', 'if a == 3 goto datagramLocal',
             'eq first (lit LoopWord1)\n    (eq (band', 'eq first (lit 0x3)\n    (eq (band', 'UdpAdmission'),
            ('loopCall_create', 'if v == 2 goto post', 'if v == 1 goto post',
             '(lit 0x2) (post frame ret) fallback', '(lit 0x1) (post frame ret) fallback', 'UdpAdmission'),
            ('loopCall_lookup', 'if v == 24 goto post', 'if v == 23 goto post',
             'eq kind (lit 0x18) (post', 'eq kind (lit 0x17) (post', 'PostLookupChecked'),
            ('unixLeaf', 'if op == 44 goto connect', 'if op == 45 goto connect',
             'eq op (lit 0x2c) (jconnect s op nb node0', 'eq op (lit 0x2d) (jconnect s op nb node0', 'UnixBindChecked'),
            ('unixLeaf_connect', 'if op == 44 goto resolved', 'if op == 42 goto resolved',
             'eq op (lit 0x2c) (ret node) (dounixReach',
             'eq op (lit 0x2a) (ret node) (dounixReach', 'UnixWriteChecked'),
            ('unixLeaf_connect', 'resolved:\nreturn node', 'resolved:\nreturn s',
             '(ret node) (dounixReach', '(ret s) (dounixReach', 'UnixWriteChecked'),
            ('unixLeaf_connect', 'if typ != 0xc000 goto refused', 'if typ != 0x8000 goto refused',
             'eq (band mode25 (lit 0xf000)) (lit 0xc000)',
             'eq (band mode25 (lit 0xf000)) (lit 0x8000)', 'UnixWriteChecked'),
        ))


if __name__ == '__main__':
    unittest.main()
