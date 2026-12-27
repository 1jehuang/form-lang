"""Private mount statfs through the path and descriptor ABIs and paired faults."""
import subprocess
import unittest

if __package__:
    from . import test_initramfs, test_procmagic
else:
    import test_initramfs
    import test_procmagic

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/vfs.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
_Static_assert(sizeof(struct statfs) == 120, "x86-64 Linux ABI");
static int verify(const struct statfs *s, int i, unsigned long total) {
    static const long flags[] = {1056, 1071, 1058, 1062, 1062, 1071, 1070, 1058};
    long magic = i == 1 ? 0x9fa0 : i == 6 ? 0x63677270 : i == 7 ? 0x1cd1 : 0x01021994;
    CHECK(s->f_type == magic && s->f_flags == flags[i]);
    CHECK(s->f_fsid.__val[0] == i + 1 && !s->f_fsid.__val[1]);
    CHECK(s->f_bsize == 4096 && s->f_frsize == 4096 && s->f_namelen == 255);
    CHECK(s->f_bfree == s->f_bavail && s->f_bfree <= s->f_blocks);
    if (magic == 0x01021994) {
        CHECK(total && s->f_blocks == total && s->f_bavail);
        CHECK(s->f_files == 65536 && s->f_ffree <= s->f_files);
    } else {
        CHECK(!s->f_blocks && !s->f_files && !s->f_ffree);
    }
    for (int j = 0; j < 4; ++j) CHECK(!s->f_spare[j]);
    return 0;
}
int main(int argc, char **argv) {
    int guest = argc == 2 && !strcmp(argv[1], "guest");
    const char *paths[] = {"/", "/proc", "/dev", "/dev/shm", "/run", "/sys",
                           "/sys/fs/cgroup", "/dev/pts", "/run/child"};
    unsigned long total = 0;
    for (int j = 0; j < (guest ? 9 : 8); ++j) {
        int i = j == 8 ? 4 : j;
        struct statfs path, desc;
        memset(&path, 0xa5, sizeof path);
        CHECK(!statfs(paths[j], &path));
        CHECK(syscall(SYS_statfs, paths[j], 1UL) == -1 && errno == EFAULT);
        if (!j) total = path.f_blocks;
        if (guest) CHECK(!verify(&path, i, total));
        if (i == 1) CHECK(path.f_type == 0x9fa0);
        for (int k = 0; k < 2; ++k) {
            int fd = open(paths[j], k ? O_PATH : O_RDONLY);
            CHECK(fd >= 0);
            memset(&desc, 0xa5, sizeof desc);
            CHECK(!fstatfs(fd, &desc));
            CHECK(syscall(SYS_fstatfs, fd, 1UL) == -1 && errno == EFAULT);
            CHECK(desc.f_type == path.f_type && desc.f_flags == path.f_flags);
            CHECK(!memcmp(&desc.f_fsid, &path.f_fsid, sizeof path.f_fsid));
            if (guest) CHECK(!verify(&desc, i, total));
            CHECK(!close(fd));
        }
    }
    puts("apistats ok");
    return 0;
}
'''


class ApiStats(test_procmagic.ProcMagic):
    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'apistats ok\n')
        return binary, native

    def test_guest(self):
        binary, native = self.probe()
        image = self.cwd / 'root.cpio'
        record = test_initramfs.record
        dirs = (b'dev', b'dev/shm', b'run', b'sys', b'sys/fs', b'sys/fs/cgroup', b'dev/pts')
        image.write_bytes(b''.join(record(name, mode=test_initramfs.DIR) for name in dirs) +
                          record(b'run/child') + record(b'probe', binary.read_bytes(), 0o100755) +
                          test_initramfs.END)
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([test_procmagic.KERNEL, backend, '--root', '--report',
                                         '--memory', '256', '--initramfs', image, '--', '/probe', 'guest'],
                                        cwd=self.cwd, input=b'', capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout, result.stderr),
                                 (0, test_initramfs.BANNER + native + b'\nForm Kernel: exit 0x0 \n', b''))

    @staticmethod
    def mutations():
        cases = [('value == 7 goto pts', 'value == 6 goto pts', None)]
        for i, name in enumerate(('dev', 'shm', 'runfs', 'sysfs', 'cgroup', 'pts'), 2):
            cases.append((f'value == {i} goto {name}', f'value == 0 goto {name}',
                          (f'eq mount (lit {i:#x})', 'eq mount z')))
        # /run has two backings. sysfs also has a fallback, and both
        # writable mounts override their default (read-only) flags.
        for device, flags in enumerate((1058, 1062, 1062, 1071, 1071, 1058), 3):
            code = f'device = {device}\nflags = {flags}'
            flow = f'(lit {device:#x}) (lit {flags:#x})'
            arms = 2 if device in (5, 6) else 1
            edits = [(flow, f'(lit 0x1) (lit {flags:#x})', arms)]
            if device in (6, 7):
                edits.append((f'(lit {device:#x}) (lit 0x42e)', '(lit 0x1) (lit 0x42e)'))
            cases.append((code, f'device = 1\nflags = {flags}', edits))
            cases.append((code, f'device = {device}\nflags = {flags ^ 1}',
                          (flow, f'(lit {device:#x}) (lit {flags ^ 1:#x})', arms)))
        for device, label in ((6, 'sysflags'), (7, 'cgflags')):
            cases.append((f'flags = 1070\n{label}:', f'flags = 1071\n{label}:',
                          (f'(lit {device:#x}) (lit 0x42e)', f'(lit {device:#x}) (lit 0x42f)')))
        for old, new, arms in (('0x63677270', '0x63677271', 2), ('0x1cd1', '0x1cd0', 1)):
            cases.append((old, new, (old, new, arms)))
        cases.extend([
            ('store64 buf 0x01021994', 'store64 buf 0x01021994 88',
             ('put z (lit 0x1021994)', 'put (lit 0x58) (lit 0x1021994)', 2), 3),
            ('value = load64 ns 8', 'value = load64 ns 16',
             ('read64 state (lit 0x8)', 'read64 state (lit 0x10)', 2)),
            ('value = 65536 - value', 'value = 65535 - value',
             [('sat capacity used', 'sat (lit 0xffff) used'),
              ('sat capacity files', 'sat (lit 0xffff) files')]),
            ('value = call kAvailable\nvalue = value >> 12',
             'value = call kAvailable\nvalue = value >> 1\nvalue = value >> 12',
             ('available (fun (free : V) =>',
              'available (fun (bytes : V) => let free := shr bytes (lit 0x1);')),
        ])
        for value, offset, plan in (('4096', 8, '(lit 0x1000)'),
                                    ('value', 16, '(pages total)'), ('value', 24, '(pages free)'),
                                    ('value', 32, '(pages free)'), ('65536', 40, 'capacity'),
                                    ('value', 48, '(sat capacity used)'), ('device', 56, 'device'),
                                    ('255', 64, '(lit 0xff)'), ('4096', 72, '(lit 0x1000)'),
                                    ('flags', 80, 'flags')):
            cases.append((f'store64 buf {value} {offset}', f'store64 buf {value} 88',
                          (f'put (lit {offset:#x}) {plan}', f'put (lit 0x58) {plan}',
                           2 if offset == 40 else 1)))
        yield 'StorageStats', cases


if __name__ == '__main__':
    unittest.main()
