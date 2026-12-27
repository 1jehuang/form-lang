"""Execute linked static ELFs and shebang scripts with and without their staging names."""
import argparse
from pathlib import Path
import subprocess
import tempfile

PROBE = r'''
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s errno=%d\n", #c, errno); return 1; } } while (0)

static int script_text(char *buf, size_t size, const char *interpreter) {
    return snprintf(buf, size, "#!%s interpret\npublic alias marker\n", interpreter);
}

// Caller supplies an unrelated argv[0]. The kernel must insert the actual
// interpreter and script names ahead of the two untouched driver arguments.
static int interpret(char **argv) {
    char path[4096], wanted[256], got[256];
    CHECK(!strcmp(argv[0], argv[3]) && !strcmp(argv[2], argv[4]));
    ssize_t n = readlink("/proc/self/exe", path, sizeof path);
    CHECK(n == (ssize_t)strlen(argv[3]) && !memcmp(path, argv[3], n));
    int len = script_text(wanted, sizeof wanted, argv[3]);
    CHECK(len > 0 && len < (int)sizeof wanted);
    int fd = open(argv[2], O_RDONLY);
    CHECK(fd >= 0 && read(fd, got, sizeof got) == len && !memcmp(got, wanted, len));
    CHECK(read(fd, got, 1) == 0 && !close(fd));
    return 74;
}

static int launch(const char *binary, const char *script) {
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        if (script) execl(script, "discarded", binary, script, (char *)0);
        else execl(binary, binary, "sentinel", binary, (char *)0);
        perror("exec alias");
        _exit(91);
    }
    int status;
    CHECK(waitpid(pid, &status, 0) == pid);
    CHECK(WIFEXITED(status) && WEXITSTATUS(status) == (script ? 74 : 73));
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 5 && !strcmp(argv[1], "interpret")) return interpret(argv);
    if (argc == 3 && !strcmp(argv[1], "sentinel")) {
        char path[4096];
        CHECK(!strcmp(argv[0], argv[2]));
        ssize_t n = readlink("/proc/self/exe", path, sizeof path);
        CHECK(n == (ssize_t)strlen(argv[2]) && !memcmp(path, argv[2], n));
        return 73;
    }
    CHECK(argc == 3);
    char original[4096], alias[4096], a[16384], b[16384];
    CHECK(snprintf(original, sizeof original, "%s/original", argv[1]) < (int)sizeof original);
    CHECK(snprintf(alias, sizeof alias, "%s/%s", argv[1], argv[2]) < (int)sizeof alias);
    int src = open(argv[0], O_RDONLY);
    CHECK(src >= 0);
    int out = open(original, O_CREAT | O_EXCL | O_WRONLY, 0755);
    CHECK(out >= 0);
    ssize_t n;
    while ((n = read(src, a, sizeof a)) > 0) CHECK(write(out, a, n) == n);
    CHECK(n == 0 && !close(out));
    CHECK(!link(original, alias));
    CHECK(!launch(alias, NULL));  // executable selected by link, original retained
    char stage[4096], script[4096], text[256];
    CHECK(snprintf(stage, sizeof stage, "%s/stage", argv[1]) < (int)sizeof stage);
    CHECK(snprintf(script, sizeof script, "%s/script", argv[1]) < (int)sizeof script);
    int len = script_text(text, sizeof text, alias);
    CHECK(len > 0 && len < (int)sizeof text);
    out = open(stage, O_CREAT | O_EXCL | O_WRONLY, 0755);
    CHECK(out >= 0 && write(out, text, len) == len && !close(out));
    CHECK(!link(stage, script));
    CHECK(!launch(alias, script));  // both originals still present
    CHECK(!unlink(stage));
    CHECK(open(stage, O_RDONLY) == -1 && errno == ENOENT);
    CHECK(!launch(alias, script));  // only the script lost its staging name
    CHECK(!unlink(original));
    CHECK(open(original, O_RDONLY) == -1 && errno == ENOENT);
    int fd = open(alias, O_RDONLY);
    CHECK(fd >= 0 && lseek(src, 0, SEEK_SET) == 0);
    while ((n = read(src, a, sizeof a)) > 0) CHECK(read(fd, b, n) == n && !memcmp(a, b, n));
    CHECK(!n && !read(fd, b, 1) && !close(src) && !close(fd));
    CHECK(!launch(alias, NULL));
    CHECK(!launch(alias, script));  // interpreter primary removed as well
    CHECK(!unlink(script));
    CHECK(!unlink(alias));
    puts("alias ok");
    return 0;
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--kernel', type=Path)
    mode.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    if args.kernel and not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        binary = root / 'probe'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-x', 'c', '-', '-o', binary],
                       cwd=root, env=env, input=PROBE.encode(), check=True, timeout=30)
        cmd = ([binary, root] if args.selftest else
               [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '15000',
                '--elf', '/probe', binary, '--', '/probe', ''])
        failures = []
        for name in ('tool', 'x-' + 'a' * 64):
            r = subprocess.run([*cmd, name], cwd=root, env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=25)
            if (r.returncode, r.stdout, r.stderr) != (0, b'alias ok\n', b''):
                failures.append((name, r.returncode, r.stdout, r.stderr))
        if failures:
            raise RuntimeError(failures)


if __name__ == '__main__':
    main()
