"""Boundary tests for a newc root passed through the published launcher."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
BANNER = b'Form Kernel: x86_64\n'
BAD_IMAGE = (126, BANNER + b'Form Kernel: invalid boot data\n', b'')
REFUSED = (126, BANNER + b'Form Kernel: executable refused\n', b'')
BAD_ARGS = (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
DIR, LINK, FILE = 0o40755, 0o120777, 0o100644


# Independent of cpio, so that malformed records can be tested as well.
def record(name, payload=b'', mode=FILE, *, links=1, check=0):
    def pad(data):
        return data + bytes(-len(data) % 4)

    fields = (1, mode, 123, 234, links, 0, len(payload), 0, 0, 0, 0, len(name) + 1, check)
    prefix = b'070701' + b''.join(f'{x:08X}'.encode() for x in fields)
    return pad(prefix + name + b'\0') + pad(payload)


END = record(b'TRAILER!!!', mode=0)
PROBE = r'''
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(int argc, char **argv) {
    char buf[16];
    struct stat st;
    CHECK(argc == 2 && !strcmp(argv[1], "two words"));
    CHECK(getenv("TAG") && !strcmp(getenv("TAG"), "utf8"));
    CHECK(read(0,buf,16)==4 && !memcmp(buf,"a\0b\xff",4));
    CHECK(!stat("/dir", &st) && st.st_mode == 040750);
    CHECK(!stat("/tmp", &st) && st.st_mode == 041777);
    CHECK(!stat("/dev/null", &st) && S_ISCHR(st.st_mode));
    CHECK(!stat("/dir/bytes", &st) && st.st_mode == 0100640 && st.st_size == 3);
    CHECK(!lstat("/alias", &st) && S_ISLNK(st.st_mode));
    int fd = open("/alias", O_RDONLY);
    CHECK(fd >= 0 && read(fd,buf,16)==3 && !memcmp(buf,"x\0y",3) && close(fd)==0);
    CHECK(write(1, "image ok\n",9)==9);
    return 0;
}
'''


class Initramfs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.image = cls.work / 'root.cpio'
        subprocess.run(['/usr/bin/cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', 'app'],
                       cwd=cls.work, input=PROBE.encode(), check=True, timeout=30)
        cls.elf = (cls.work / 'app').read_bytes()
        cls.app = record(b'app', cls.elf, 0o100755)

    def run_guest(self, data, entry='/app', backend='--kvm', options=None):
        self.image.write_bytes(data)
        if options is None:
            options = ['--initramfs', self.image]
        result = subprocess.run([KERNEL, backend, '--report', '--memory', '256', '--stdin',
                                 '--env', 'TAG=utf8', *options, '--', entry, 'two words'],
                                cwd=self.work, env={'PATH': '/usr/bin'}, timeout=45,
                                input=b'a\0b\xff', capture_output=True)
        return result.returncode, result.stdout, result.stderr

    def test_image(self):
        # Deliberately install child before parent, use an absolute and a
        # relative link, strip set-id bits, and try to chmod a synthetic dir.
        data = (record(b'.', mode=DIR, links=3) + record(b'./dir/bytes', b'x\0y', 0o106640) +
                record(b'dir', mode=0o40750, links=2) + record(b'alias', b'/dir/bytes', LINK) +
                record(b'tmp', mode=0o40000) + record(b'init', b'app', LINK) + self.app + END)
        for backend, pad in [('--tcg', 0), ('--kvm', 15)]:
            with self.subTest(backend=backend):
                self.assertEqual(self.run_guest(data + bytes(pad), '/init', backend),
                                 (0, BANNER + b'image ok\n\nForm Kernel: exit 0x0 \n', b''))

    def test_large_image(self):
        # No 8,192-entry flat binding table: the program and its input both
        # come after that many distinct files. Exercise a full-size absolute
        # guest name, including 255-byte components and the leading slash.
        path = (b'x' * 255 + b'/') * 15 + b'y' * 254
        self.assertEqual(len(b'/' + path), 4095)
        payload = (record(b'dir', mode=0o40750) + record(b'dir/bytes', b'x\0y', 0o100640) +
                   record(b'alias', b'/dir/bytes', LINK) + self.app)
        many = b''.join(record(f'lib/item{i:04x}'.encode()) for i in range(8192))
        self.assertEqual(self.run_guest(many + record(path) + payload + END),
                         (0, BANNER + b'image ok\n\nForm Kernel: exit 0x0 \n', b''))
        self.assertEqual(self.run_guest(payload + record(path + b'y') + END), BAD_IMAGE)

        # Repeated directory records consume the record budget, not new
        # nodes. Check the inclusive bound independently of the inode cap.
        directory = record(b'cache', mode=DIR)
        full = payload + directory * (65536 - 4)
        self.assertEqual(self.run_guest(full + END),
                         (0, BANNER + b'image ok\n\nForm Kernel: exit 0x0 \n', b''))
        self.assertEqual(self.run_guest(full + directory + END), BAD_IMAGE)

    def test_single_source(self):
        root = ['--initramfs', self.image]
        for extra in [root, ['--dir', '/usr/lib', '/usr/lib'],
                      ['--file', '/data', self.image], ['--tree', '/work', self.work],
                      ['--elf', '/true', '/usr/bin/true']]:
            for options in [root + extra, extra + root]:
                with self.subTest(options=options):
                    self.assertEqual(self.run_guest(self.app + END, options=options), BAD_ARGS)
        for name in ['root.cpio', str(self.work) + '/../root.cpio', str(self.work) + '//root.cpio']:
            with self.subTest(name=name):
                self.assertEqual(self.run_guest(self.app + END, options=['--initramfs', name]), BAD_ARGS)

    def test_no_fallback(self):
        # Even an executable on the host cannot satisfy an absent image path.
        for entry, obj in [('/usr/bin/echo', b''), ('/app', record(b'app', self.elf)),
                           ('/app', record(b'app', b'/usr/bin/true', LINK)),
                           ('/app', record(b'app', b'other', LINK) + record(b'other', b'app', LINK))]:
            with self.subTest(entry=entry, size=len(obj)):
                self.assertEqual(self.run_guest(obj + END, entry), REFUSED)

    def test_partial_image_is_not_bootable(self):
        # An otherwise valid program precedes the bad record. A partial
        # decode, early EOF or unchecked trailer must not reach exec.
        bad = {
            'missing trailer': b'', 'truncated header': END[:109], 'short trailer': END[:-1],
            'crc': b'070702' + END[6:], 'hex': END[:70] + b'Z' + END[71:],
            'size overflow': END[:54] + b'FFFFFFFF' + END[62:],
            'huge name': END[:94] + b'FFFFFFFF' + END[102:],
            'missing terminator': END[:120] + b'!', 'multiple streams': END + END,
            'bad tail byte': END + bytes(8) + b'!', 'bad tail word': END + b'!' + bytes(7),
            'trailer data': record(b'TRAILER!!!', b'!'),
            'checksum': record(b'x', check=1) + END,
            'duplicate file': record(b'./app') + END,
            'duplicate root': record(b'.', mode=DIR) * 2 + END,
            'not root directory': record(b'.') + END,
            'not directory': record(b'app/child') + END,
            'link as parent': record(b'etc', b'tmp', LINK) + record(b'etc/write') + END,
            'bad link': record(b'etc', b'tmp\0bad', LINK) + END,
            'empty link': record(b'etc', b'', LINK) + END,
            'long link': record(b'etc', b'a' * 4096, LINK) + END,
            'directory data': record(b'etc', b'x', DIR) + END,
            'hard link': record(b'x', links=2) + END, 'no links': record(b'x', links=0) + END,
            'device': record(b'null', mode=0o20666) + END, 'fifo': record(b'pipe', mode=0o10644) + END,
            'bad mode': record(b'x', mode=0x18000) + END,
        }
        for name in [b'', b'/', b'/etc', b'./', b'../x', b'x/..', b'x/./y', b'x//y', b'x/',
                     b'name\0suffix', b'x' * 256, b'proc/self/extra', b'dev/extra', b'dev/null']:
            bad[name] = record(name) + END
        for label, payload in bad.items():
            with self.subTest(label=label):
                self.assertEqual(self.run_guest(self.app + payload), BAD_IMAGE)


if __name__ == '__main__':
    unittest.main()
