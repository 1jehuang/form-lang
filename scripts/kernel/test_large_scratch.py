"""Compiler-style relative outputs. Direct KVM needs 8 GiB free scratch space."""
import argparse
import fcntl
import os
from pathlib import Path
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
enum { MIB = 1024*1024, LOW = 64*MIB, CHUNK = 65536, END = LOW+CHUNK+37 };
static unsigned char expected[CHUNK], actual[CHUNK];

// Include the block number so a stale copy of an earlier chunk is detectable.
static void pattern(unsigned pos) {
    unsigned x = 1 + pos / CHUNK;
    for (unsigned i = 0; i < CHUNK; ++i) {
        x = x * 1664525u + 1013904223u;
        expected[i] = x >> 24;
    }
}

static int append(int fd, unsigned start, unsigned end) {
    for (unsigned pos = start; pos < end; pos += CHUNK) {
        pattern(pos);
        unsigned n = end-pos < CHUNK ? end-pos : CHUNK;
        for (unsigned done = 0; done < n;) {
            ssize_t k = write(fd, expected+done, n-done);
            OK(k > 0);
            done += k;
        }
    }
    return 0;
}

static int verify(int fd) {
    struct stat st;
    OK(!fstat(fd, &st) && st.st_size == END);
    OK(pread(fd, actual, 1, END) == 0);
    for (unsigned pos = 0; pos < END; pos += CHUNK) {
        pattern(pos);
        unsigned n = END-pos < CHUNK ? END-pos : CHUNK;
        for (unsigned done = 0; done < n;) {
            ssize_t k = pread(fd, actual+done, n-done, pos+done);
            OK(k > 0);
            done += k;
        }
        OK(!memcmp(expected, actual, n));
    }
    return 0;
}

static int space(fsblkcnt_t *free_blocks) {
    struct statvfs v;
    OK(!statvfs("/", &v));
    OK(v.f_frsize == 4096 && v.f_blocks == 2097152);
    OK(v.f_bavail == v.f_bfree && v.f_bfree <= v.f_blocks);
    *free_blocks = v.f_bfree;
    return 0;
}

int main(int argc, char **argv) {
    OK(argc == 2);
    int scratch = !strcmp(argv[1], "scratch"), ram = !strcmp(argv[1], "ram");
    OK(ram || scratch || !strcmp(argv[1], "native"));
    if (ram || scratch) OK(!chdir("/tmp"));
    int fd = open("output.tmp", O_CREAT|O_EXCL|O_RDWR, 0600);
    OK(fd >= 0);
    struct stat st;
    if (ram) {
        // Without a scratch grant the old boundary is still inclusive.
        OK(!ftruncate(fd, LOW));
        OK(ftruncate(fd, LOW+1) == -1 && errno == EFBIG);
        OK(pwrite(fd, "x", 1, LOW) == -1 && errno == EFBIG);
        OK(!fstat(fd, &st) && st.st_size == LOW);
        OK(!close(fd) && !unlink("output.tmp"));
        puts("ram");
        return 0;
    }

    fsblkcnt_t empty = 0, low = 0, charged = 0, now = 0;
    if (scratch) OK(!space(&empty));
    OK(!append(fd, 0, LOW));
    if (scratch) OK(!space(&low) && low < empty);
    OK(!append(fd, LOW, END));
    OK(!fstat(fd, &st) && st.st_size == END);
    if (scratch) {
        // Replacement storage is charged in full, including the old prefix.
        OK(!space(&charged) && charged < low && low-charged >= (END+4095)/4096);
        OK(ftruncate(fd, 1024LL*MIB+1) == -1 && errno == EFBIG);
        OK(!space(&now) && now == charged);
        OK(!fstat(fd, &st) && st.st_size == END);
    }
    pattern(0);
    OK(pread(fd, actual, 37, 0) == 37 && !memcmp(actual, expected, 37));
    pattern(LOW+CHUNK);
    OK(pread(fd, actual, 37, END-37) == 37 && !memcmp(actual, expected, 37));
    OK(!ftruncate(fd, LOW+13));
    OK(!fstat(fd, &st) && st.st_size == LOW+13 && pread(fd, actual, 1, LOW+13) == 0);
    if (scratch) OK(!space(&now) && now == charged);
    OK(!ftruncate(fd, END));
    OK(pread(fd, actual, 37, END-37) == 37);
    for (unsigned i = 0; i < 37; ++i) OK(!actual[i]);
    OK(lseek(fd, LOW, SEEK_SET) == LOW && !append(fd, LOW, END));
    OK(!close(fd) && !rename("output.tmp", "output.bin"));
    OK(stat("output.tmp", &st) == -1 && errno == ENOENT);
    fd = open("output.bin", O_RDONLY);
    OK(fd >= 0 && !verify(fd) && !close(fd));
    if (scratch) OK(!space(&now) && now == charged);
    OK(!unlink("output.bin"));
    if (scratch) OK(!space(&now) && now == charged);
    puts(argv[1]);
    return 0;
}
'''


def run(root, cmd, mode):
    result = subprocess.run([*cmd, mode], cwd=root, stdin=subprocess.DEVNULL,
                            env={'PATH': '/usr/bin:/bin'}, capture_output=True, timeout=90)
    if (result.returncode, result.stdout, result.stderr) != (0, (mode + '\n').encode(), b''):
        raise RuntimeError(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--selftest', action='store_true')
    mode.add_argument('--kernel', type=Path)
    args = parser.parse_args()
    if args.kernel and not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        binary = root / 'probe'
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), cwd=root,
                       check=True, timeout=30, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)})
        if args.selftest:
            # Linux checks only functional file behavior, not Form limits or charges.
            run(root, [binary], 'native')
            return
        scratch = root / 'scratch'
        scratch.mkdir(mode=0o700)
        binding = ['--memory', '512', '--ticks', '6000', '--wall-ms', '60000',
                   '--elf', '/probe', binary, '--', '/probe']
        with args.kernel.open('rb') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            run(root, [args.kernel, '--kvm', *binding], 'ram')
            run(root, [args.kernel, '--kvm', '--scratch', scratch, *binding], 'scratch')
            scratch.rmdir()  # no named scratch files may remain


if __name__ == '__main__':
    main()
