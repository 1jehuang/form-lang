"""Direct KVM scratch and live executable ABI regression. Requires 8 GiB free."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/openat2.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/statvfs.h>
#include <sys/syscall.h>
#include <unistd.h>
#define OK(c) do { if (!(c)) { printf("probe line %d: errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(c, e) OK((c) == -1 && errno == (e))
static const char exe[] = "/proc/self/exe";
extern const unsigned char __ehdr_start[];
static unsigned char buf[16384];

static int files(int scratch) {
    struct statvfs before, empty, after;
    struct stat st;
    OK(!statvfs("/", &before));
    OK(before.f_frsize == 4096 && before.f_bavail > 0);
    OK(before.f_bavail == before.f_bfree && before.f_bfree <= before.f_blocks);
    if (scratch) OK(before.f_blocks == 2097152 && before.f_bfree == before.f_blocks);
    else OK(before.f_blocks < 2097152);
    int fd = open("/tmp/work", O_RDWR|O_CREAT|O_EXCL, 0600);
    OK(fd >= 0 && !fstat(fd, &st) && st.st_size == 0 && read(fd, buf, 1) == 0);
    OK(!statvfs("/", &empty));
    OK(write(fd, "head", 4) == 4);
    OK(pwrite(fd, "middle", 6, 4095) == 6);
    OK(pwrite(fd, "tail", 4, 12288) == 4);
    OK(!fstat(fd, &st) && st.st_size == 12292);
    memset(buf, 255, sizeof buf);
    OK(pread(fd, buf, sizeof buf, 0) == 12292);
    OK(!memcmp(buf, "head", 4) && !memcmp(buf+4095, "middle", 6) && !memcmp(buf+12288, "tail", 4));
    for (int i=4; i<12288; i++) if (i<4095 || i>=4101) OK(buf[i] == 0);
    OK(!statvfs("/", &after));
    if (scratch) {
        // Growth from a 4 KiB file to 8 and then 16 KiB charges both replacements.
        OK(after.f_blocks == before.f_blocks && after.f_bavail == after.f_bfree);
        OK(after.f_bfree + 6 == empty.f_bfree);
    }
    unsigned char *p = mmap(NULL, sizeof buf, PROT_READ|PROT_WRITE, MAP_PRIVATE, fd, 0);
    OK(p != MAP_FAILED && !memcmp(p, buf, 12292) && p[12292] == 0);
    OK(pwrite(fd, "Q", 1, 0) == 1);
    if (scratch) OK(p[0] == 'h');  // File writes cannot affect the copied full page.
    p[1] = 'X';
    OK(pread(fd, buf, 2, 0) == 2 && !memcmp(buf, "Qe", 2));
    OK(!munmap(p, sizeof buf));
    p = mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_SHARED, fd, 0);
    if (scratch) OK(p == MAP_FAILED && errno == EOPNOTSUPP);
    else {
        OK(p != MAP_FAILED);
        p[0] = 'Z';
        OK(pread(fd, buf, 1, 0) == 1 && buf[0] == 'Z');
        OK(!munmap(p, 4096));
    }
    OK(!ftruncate(fd, 1) && pwrite(fd, "!", 1, 12288) == 1);
    OK(pread(fd, buf, sizeof buf, 0) == 12289 && buf[12288] == '!');
    for (int i=1; i<12288; i++) OK(buf[i] == 0);
    // Leave the named file and descriptor live through VM teardown.
    return 0;
}

static int image(void) {
    struct stat live, path;
    int fd = open(exe, O_RDONLY);
    OK(fd >= 0 && read(fd, buf, 4096) == 4096);
    OK(!memcmp(buf, "\177ELF", 4) && !memcmp(buf, __ehdr_start, 4096));
    OK(!fstat(fd, &live) && !close(fd));
    FAIL(open(exe, O_DIRECTORY), ENOTDIR);
    FAIL(open(exe, O_NOFOLLOW), ELOOP);
    FAIL(open(exe, O_WRONLY), ETXTBSY);
    FAIL(open(exe, O_RDWR), ETXTBSY);
    FAIL(open(exe, O_RDONLY|O_TRUNC), ETXTBSY);
    FAIL(open(exe, O_EXCL|O_CREAT, 0600), EEXIST);
    fd = open(exe, O_PATH);
    OK(fd >= 0 && !fstat(fd, &path) && !close(fd));
    OK(S_ISREG(path.st_mode) && path.st_size == live.st_size && path.st_ino == live.st_ino);
    struct open_how how = {0};
    fd = syscall(SYS_openat2, AT_FDCWD, exe, &how, sizeof how);
    OK(fd >= 0 && !close(fd));
    const int scopes[] = {RESOLVE_NO_MAGICLINKS, RESOLVE_NO_SYMLINKS, RESOLVE_NO_XDEV,
                          RESOLVE_BENEATH, RESOLVE_IN_ROOT, RESOLVE_CACHED};
    const int errors[] = {ELOOP, ELOOP, EXDEV, EXDEV, EXDEV, EAGAIN};
    for (unsigned i=0; i<sizeof scopes/sizeof *scopes; i++) {
        how.resolve = scopes[i];
        FAIL(syscall(SYS_openat2, AT_FDCWD, exe, &how, sizeof how), errors[i]);
    }
    return 0;
}

static int copy_exec(void) {
    // Archive entries are immutable. Execute a writable namespace copy.
    int src = open("/probe", O_RDONLY);
    int dst = open("/tmp/live", O_WRONLY|O_CREAT|O_EXCL, 0700);
    OK(src >= 0 && dst >= 0);
    ssize_t n;
    while ((n = read(src, buf, sizeof buf)) > 0) OK(write(dst, buf, n) == n);
    OK(n == 0 && !close(src) && !close(dst));
    execl("/tmp/live", "/tmp/live", "renamed", NULL);
    return 1;
}

static int replace(void) {
    int fd = open(exe, O_RDONLY);
    OK(fd >= 0 && read(fd, buf, 4) == 4 && !memcmp(buf, "\177ELF", 4) && !close(fd));
    fd = open("/replacement", O_WRONLY|O_CREAT|O_EXCL, 0700);
    OK(fd >= 0 && write(fd, "new", 3) == 3 && !close(fd));
    OK(!rename("/replacement", "/tmp/live"));
    fd = open("/tmp/live", O_RDONLY);
    OK(fd >= 0 && read(fd, buf, 4) == 3 && !memcmp(buf, "new", 3) && !close(fd));
    FAIL(open(exe, O_RDONLY), ENOENT);
    return 0;
}

int main(int argc, char **argv) {
    OK(argc == 2);
    if (!strcmp(argv[1], "image")) OK(!image());
    else if (!strcmp(argv[1], "replace")) OK(!copy_exec());
    else if (!strcmp(argv[1], "renamed")) {
        OK(!replace());
        puts("replace");
        return 0;
    }
    else OK(!files(!strcmp(argv[1], "scratch")));
    puts(argv[1]);
    return 0;
}
'''


def compile_probe(work):
    binary = work / 'probe'
    subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                   input=PROBE.encode(), cwd=work, env=dict(os.environ, TMPDIR=str(work)), check=True)
    return binary


def exercise(kernel, work):
    binary = compile_probe(work)
    scratch = work / 'scratch'
    scratch.mkdir(mode=0o700)
    option = ('--scratch', scratch)

    def check(args, mode, expected):
        cmd = [kernel, *args, '--memory', '256', '--elf', '/probe', binary, '--', '/probe', mode]
        p = subprocess.run(cmd, cwd=work, stdin=subprocess.DEVNULL, capture_output=True, timeout=60)
        if list(scratch.iterdir()):
            raise AssertionError(('leaked scratch files', list(scratch.iterdir())))
        if (p.returncode, p.stdout, p.stderr) != expected:
            raise AssertionError((cmd, p.returncode, p.stdout, p.stderr))

    invalid = (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
    for args in [('--kvm', '--scratch', 'scratch'), ('--kvm', *option, *option),
                 ('--pair', *option), (*option, '--pair'), ('--tcg', *option), (*option, '--tcg')]:
        check(args, 'invalid', invalid)
    for mode in ('ram', 'image', 'replace', 'scratch', 'scratch'):
        args = ('--kvm', *option) if mode == 'scratch' else ('--kvm',)
        check(args, mode, (0, (mode + '\n').encode(), b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=ROOT / '.lake/serverless/form-kernel')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(parser.parse_args().kernel.resolve(), Path(tmp).resolve())
    print('scratch and live executable checks passed')
