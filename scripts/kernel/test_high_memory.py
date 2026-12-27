"""Private RAM ABI and residency. --selftest uses 52 MiB on Linux.

Only the --kernel 5120 MiB case touches more than 3 GiB. The 48 GiB
case checks capacity with a small working set, not a 48 GiB stress test.
"""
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
#include <string.h>
#include <sys/statvfs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/sysinfo.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { dprintf(2,"high-memory line %d errno %d\n",__LINE__,errno); _exit(1); } } while (0)
#define MIB (1024UL * 1024)
#define PAGE 4096UL
#define WORDS(n) ((n) / sizeof(uint64_t))
typedef volatile uint64_t *Region;

static Region fresh(void *hint, size_t bytes) {
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
    if (hint) flags |= MAP_FIXED_NOREPLACE;
    void *p = mmap(hint, bytes, PROT_READ | PROT_WRITE, flags, -1, 0);
    CHECK(p != MAP_FAILED && (!hint || p == hint));
    return p;
}

static void release(Region p, size_t bytes) {
    CHECK(munmap((void *)p, bytes) == 0);
}

// Use distinct generations and offsets. Verify after all writes so that
// aliases between different pages or chunks cannot pass a local readback.
static void fill(Region p, size_t bytes, uint64_t tag) {
    for (size_t i = 0; i < WORDS(bytes); ++i) p[i] = (tag << 48) | i;
}

static void verify(Region p, size_t bytes, uint64_t tag) {
    for (size_t i = 0; i < WORDS(bytes); ++i) CHECK(p[i] == ((tag << 48) | i));
}

static void zeroed(Region p, size_t bytes) {
    for (size_t i = 0; i < WORDS(bytes); ++i) CHECK(p[i] == 0);
}

// Guest moveCall needs a vacant destination. Reserve and release it first
// so the move is forced, not an in-place expansion.
static Region move(Region p, size_t bytes, uint64_t tag) {
    Region dst = fresh(NULL, bytes + PAGE);
    release(dst, bytes + PAGE);
    Region q = mremap((void *)p, bytes, bytes + PAGE,
                      MREMAP_MAYMOVE | MREMAP_FIXED, (void *)dst);
    CHECK(q == dst);
    verify(q, bytes, tag);
    zeroed(q + WORDS(bytes), PAGE);
    fill(q, bytes + PAGE, tag + 1);
    verify(q, bytes + PAGE, tag + 1);
    return q;
}

// ABI evidence, not a GPA probe. Keep the read-only executable page
// mapped after closing its fd. Its backing is the low boot image, not
// scratch. Borrowing vs copying and private frame choice are kernel policy.
static const unsigned char *image;
static unsigned char original[PAGE];
static int marker = -1;
static const char sentinel[] = "scratch independent of RAM";
static struct statvfs charged;

static void reports(unsigned long mib) {
    struct sysinfo before, after;
    char buf[4096];
    CHECK(!sysinfo(&before));
    int fd = open("/proc/meminfo", O_RDONLY);
    CHECK(fd >= 0);
    ssize_t n = read(fd, buf, sizeof buf - 1);
    CHECK(n > 0 && !close(fd) && !sysinfo(&after));
    buf[n] = 0;
    unsigned long total, free_k, avail;
    int used = 0;
    CHECK(sscanf(buf, "MemTotal: %lu kB\nMemFree: %lu kB\nMemAvailable: %lu kB%n",
                 &total, &free_k, &avail, &used) == 3 && used && buf[used] == '\n');
    CHECK(total == after.totalram * after.mem_unit / 1024 && free_k <= total && avail <= total);
    if (mib) {
        CHECK(before.mem_unit == 1 && after.mem_unit == 1);
        CHECK(total == mib * 1024 && before.totalram == mib * MIB);
        CHECK(free_k == avail && free_k && before.freeram / 1024 >= free_k && after.freeram / 1024 <= free_k);
        if (mib == 6145) CHECK(free_k > 3072 * 1024);
    }
}

static void prepare(unsigned long mib) {
    reports(mib);
    int fd = open("/proc/self/exe", O_RDONLY);
    CHECK(fd >= 0 && read(fd, original, PAGE) == PAGE && !memcmp(original, "\177ELF", 4));
    image = mmap(NULL, PAGE, PROT_READ, MAP_PRIVATE, fd, 0);
    CHECK(image != MAP_FAILED && !close(fd));
    marker = open(mib ? "/tmp/ram-marker" : "ram-marker", O_RDWR|O_CREAT|O_EXCL, 0600);
    CHECK(marker >= 0);
    struct statvfs empty;
    if (mib) CHECK(!statvfs("/", &empty));
    CHECK(pwrite(marker, sentinel, sizeof sentinel, PAGE) == sizeof sentinel);
    if (mib) {
        CHECK(!statvfs("/", &charged));
        CHECK(charged.f_frsize == PAGE && charged.f_blocks == 2097152);
        CHECK(empty.f_blocks == charged.f_blocks && empty.f_bfree == charged.f_bfree + 2);
    }
}

static void intact(void) {
    if (marker < 0) return;
    char data[sizeof sentinel];
    CHECK(!memcmp(image, original, PAGE));
    CHECK(pread(marker, data, sizeof data, PAGE) == sizeof data && !memcmp(data, sentinel, sizeof data));
    if (charged.f_blocks) {
        struct statvfs now;
        CHECK(!statvfs("/", &now));
        CHECK(now.f_blocks == charged.f_blocks && now.f_bfree == charged.f_bfree);
    }
}


static void private_copy(void) {
    const size_t n = 4 * MIB;
    Region p = fresh(NULL, n);
    CHECK(p[WORDS(n) - 1] == 0);
    p[WORDS(n) - 1] = 73;
    CHECK(p[0] == 0 && p[WORDS(n) - 1] == 73);
    fill(p, n, 1);
    intact();
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        verify(p, n, 1);
        fill(p, n, 2);
        verify(p, n, 2);
        intact();
        _exit(0);
    }
    int status;
    CHECK(waitpid(child, &status, 0) == child);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 0);
    verify(p, n, 1);
    intact();
    Region q = move(p, n, 1);
    Region reused = fresh((void *)p, n);
    zeroed(reused, n);
    fill(reused, n, 3);
    verify(q, n + PAGE, 2);
    verify(reused, n, 3);
    intact();
    release(q, n + PAGE);
    release(reused, n);
}

static void resident(size_t chunk) {
    // Six 512 MiB extents plus 4 MiB. Keep all seven live through
    // readback. No fork in this phase, even in the small Linux control.
    Region p[6];
    for (unsigned j = 0; j < 6; ++j) {
        p[j] = fresh(NULL, chunk);
        fill(p[j], chunk, 10 + j);
    }
    const size_t n = 4 * MIB;
    Region tail = fresh(NULL, n);
    fill(tail, n, 20);
    tail = move(tail, n, 20);
    for (unsigned j = 0; j < 6; ++j) verify(p[j], chunk, 10 + j);
    verify(tail, n + PAGE, 21);
    release(tail, n + PAGE);
    void *hole = (void *)p[1];
    release(p[1], chunk);
    p[1] = fresh(hole, chunk);
    zeroed(p[1], chunk);
    fill(p[1], chunk, 30);
    for (unsigned j = 0; j < 6; ++j) verify(p[j], chunk, j == 1 ? 30 : 10 + j);
    for (unsigned j = 0; j < 6; ++j) release(p[j], chunk);
}

int main(int argc, char **argv) {
    CHECK(argc == 2 || (argc == 3 && !strcmp(argv[2], "combined")));
    unsigned long mib = strtoul(argv[1], NULL, 10);
    struct sysinfo info;
    CHECK(sysinfo(&info) == 0);
    CHECK(info.mem_unit && info.totalram);
    if (mib) {
        CHECK(info.mem_unit == 1);
        CHECK(info.totalram == mib * MIB);
    }
    if (argc == 3 || !mib) {
        CHECK(!mib || mib == 3073 || mib == 6145);
        prepare(mib);
        private_copy();
        intact();
        CHECK(!close(marker) && !munmap((void *)image, PAGE));
        reports(mib);
    } else private_copy();
    if (!mib || mib == 5120) resident(mib ? 512 * MIB : 8 * MIB);
    printf("high-memory %lu ok\n", mib);
    return 0;
}
'''


def run(root, command, mib, timeout):
    result = subprocess.run(command, cwd=root, stdin=subprocess.DEVNULL,
                            env={'PATH': '/usr/bin:/bin'}, capture_output=True, timeout=timeout)
    expected = ((1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
                if mib is None else (0, f'high-memory {mib} ok\n'.encode(), b''))
    if (result.returncode, result.stdout, result.stderr) != expected:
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
        binary = root / 'high-memory'
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), cwd=root,
                       check=True, timeout=30, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)})
        if args.selftest:
            run(root, [binary, '0'], 0, 30)
            return
        binding = ['--elf', '/high-memory', binary, '--', '/high-memory']
        # Serialize concurrent invocations against this launcher without a lockfile.
        with args.kernel.open('rb') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            for backend, mib in [('--kvm', 49153), ('--tcg', 3073), ('--pair', 3073)]:
                run(root, [args.kernel, backend, '--memory', str(mib), *binding, str(mib)], None, 30)
            # Mixed bindings, not an SMP concurrency or residency stress test.
            for mib in (3073, 6145):
                scratch = root / f'scratch-{mib}'
                scratch.mkdir(mode=0o700)
                run(root, [args.kernel, '--kvm', '--cpus', '3', '--scratch', scratch,
                           '--memory', str(mib), '--ticks', '4500', '--wall-ms', '45000',
                           *binding, str(mib), 'combined'], mib, 65)
                scratch.rmdir()  # fail on any leaked named scratch file
            for mib in (3072, 3073, 4097, 49152, 5120):
                seconds = 240 if mib == 5120 else 45
                run(root, [args.kernel, '--kvm', '--memory', str(mib), '--ticks', str(seconds * 100),
                           '--wall-ms', str(seconds * 1000), *binding, str(mib)], mib, seconds + 20)


if __name__ == '__main__':
    main()
