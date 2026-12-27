"""Disposable PC Multiboot scratch threshold. Supply authenticated ELF and pack.

Requires a host budget for one 15 GiB TCG VM. The same ordinary initrd is
used for all three boots. Only the PC firmware map can grant scratch.
"""
import argparse
import fcntl
import os
from pathlib import Path
import struct
import subprocess
import tempfile

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s errno %d\n", __LINE__, #c, errno); return 1; } } while (0)
enum { PAGE = 4096, BLOCKS = 2097152, SIZE = 3*PAGE+17 };
static unsigned char src[SIZE], dst[SIZE];

static int charged(fsblkcnt_t start, unsigned used) {
    struct statvfs s;
    OK(!statvfs("/", &s));
    OK(s.f_frsize == PAGE && s.f_blocks == BLOCKS);
    OK(s.f_bavail == s.f_bfree && s.f_bfree + used == start);
    return 0;
}

int main(int argc, char **argv) {
    int native = argc == 2 && !strcmp(argv[1], "native");
    OK(native || argc == 1);
    struct statvfs s;
    OK(!statvfs("/", &s));
    int scratch = !native && s.f_blocks == BLOCKS;
    if (!native) {
        OK(s.f_frsize == PAGE && s.f_bfree > 0 && s.f_bavail == s.f_bfree);
        OK(s.f_bfree <= s.f_blocks);
        if (scratch) OK(s.f_bfree == BLOCKS);
        else OK(s.f_blocks <= 3072*256);
        OK(!chdir("/tmp"));
    }
    int fd = open("pc.out", O_CREAT|O_EXCL|O_RDWR, 0600);
    OK(fd >= 0);
    OK(!statvfs("/", &s));
    fsblkcnt_t start = s.f_bfree;
    for (unsigned i=0; i<SIZE; ++i) src[i] = 1 + i%251;
    OK(write(fd, src, PAGE) == PAGE);
    if (scratch) OK(!charged(start, 0));  // Initial page already reserved.
    OK(write(fd, src+PAGE, PAGE) == PAGE);
    if (scratch) OK(!charged(start, 2));
    OK(write(fd, src+2*PAGE, SIZE-2*PAGE) == SIZE-2*PAGE);
    if (scratch) OK(!charged(start, 6));  // Both replacements remain charged.
    OK(pread(fd, dst, SIZE, 0) == SIZE && !memcmp(src, dst, SIZE));
    OK(!ftruncate(fd, 13) && pread(fd, dst, 1, 13) == 0);
    if (scratch) OK(!charged(start, 6));
    // Regrowth reuses capacity, but must not reveal discarded contents.
    OK(pwrite(fd, src+SIZE-1, 1, SIZE-1) == 1);
    OK(pread(fd, dst, SIZE, 0) == SIZE && !memcmp(src, dst, 13));
    for (unsigned i=13; i<SIZE-1; ++i) OK(dst[i] == 0);
    OK(dst[SIZE-1] == src[SIZE-1]);
    if (scratch) OK(!charged(start, 6));
    OK(!close(fd) && !unlink("pc.out"));
    if (scratch) OK(!charged(start, 6));
    puts(native ? "native" : scratch ? "scratch" : "ram");
    return 0;
}
'''


def decode(wire, status):
    streams = [bytearray() for _ in range(4)]
    pos = 0
    while pos + 3 <= len(wire):
        tag, size = struct.unpack_from('<BH', wire, pos)
        pos += 3
        if not 1 <= tag <= 4 or not 1 <= size <= 16384 or pos + size > len(wire):
            raise ValueError('bad debug frame')
        if tag == 4:
            code = wire[pos]
            if size != 1 or pos + 1 != len(wire) or status != 2 * min(code + 1, 127) + 1:
                raise ValueError('invalid terminal or QEMU status')
            if not streams[3].startswith(b'Form Kernel: x86_64\n'):
                raise ValueError('missing kernel banner')
            return tuple(bytes(s) for s in streams[1:]) + (code,)
        streams[tag].extend(wire[pos:pos+size])
        pos += size
    raise ValueError('missing terminal frame')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--selftest', action='store_true')
    mode.add_argument('--kernel', type=Path)
    parser.add_argument('--pack', type=Path)
    args = parser.parse_args()
    if args.selftest and args.pack:
        parser.error('--selftest takes no pack')
    if args.kernel and not (args.kernel.is_absolute() and args.pack and args.pack.is_absolute()):
        parser.error('supply --kernel ABS --pack ABS')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        probe, boot = root / 'probe', root / 'boot'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-x', 'c', '-', '-o', probe], input=PROBE.encode(), cwd=root,
                       check=True, timeout=30, env=env)
        if args.selftest:
            result = subprocess.run([probe, 'native'], cwd=root, stdin=subprocess.DEVNULL,
                                    capture_output=True, check=True, timeout=10, env=env)
            if (result.stdout, result.stderr) != (b'native\n', b''):
                raise AssertionError(result)
            return
        with boot.open('xb') as output:
            subprocess.run([args.pack, '6000', '1', '1', '0', '/probe', '/probe', probe],
                           stdin=subprocess.DEVNULL, stdout=output, cwd=root, check=True,
                           env={}, timeout=30)
        with args.kernel.open('rb') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for mib in (3072, 15359, 15360):
                cmd = ['qemu-system-x86_64', '-no-user-config', '-nodefaults', '-machine', 'pc',
                       '-accel', 'tcg', '-cpu', 'max', '-smp', '1', '-m', str(mib),
                       '-display', 'none', '-debugcon', 'stdio', '-monitor', 'none',
                       '-net', 'none', '-no-reboot', '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
                       '-kernel', args.kernel, '-initrd', boot]
                result = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=90)
                out, err, diag, code = decode(result.stdout, result.returncode)
                expected = b'scratch\n' if mib == 15360 else b'ram\n'
                if code or out != expected or err or result.stderr:
                    raise AssertionError((mib, code, out, err, diag, result.stderr))


if __name__ == '__main__':
    main()
