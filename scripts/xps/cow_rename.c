/* Disposable Form guest only. Failure status is the CHECK line. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <linux/fs.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define A15 "aaaaaaaaaaaaaaa"
#define A75 A15 A15 A15 A15 A15
#define LEVEL A75 A75 A75 A15 A15 "/"
#define PREFIX LEVEL LEVEL LEVEL LEVEL LEVEL LEVEL LEVEL
#define P "/persist/" PREFIX
_Static_assert(sizeof LEVEL == 257 && sizeof PREFIX == 1793, "seven 255-byte components");
_Static_assert(sizeof P "fff/" + 252 <= 4096, "generic path including NUL");

/* Create each ancestor exclusively, including paths beyond the old 255 limit. */
static int nest(const char *root, dev_t device)
{
    char path[sizeof P];
    size_t n = strlen(root);
    if (n + sizeof PREFIX > sizeof path) return 0;
    memcpy(path, root, n);
    for (int i = 0; i < 7; ++i) {
        struct stat st;
        memcpy(path + n, LEVEL, 255);
        n += 255;
        path[n] = 0;
        if (mkdir(path, 0700) || stat(path, &st) || st.st_dev != device ||
            !S_ISDIR(st.st_mode) || (st.st_mode & 07777) != 0700 ||
            st.st_uid != 0 || st.st_gid != 0) return 0;
        path[n++] = '/';
    }
    return 1;
}

static int put(int dir, const char *name, char value)
{
    int fd = openat(dir, name, O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (fd < 0) return 0;
    ssize_t n = write(fd, &value, 1);
    return !close(fd) && n == 1;
}

static int has(int dir, const char *name, char value)
{
    char buf[2];
    int fd = openat(dir, name, O_RDONLY);
    if (fd < 0) return 0;
    ssize_t n = read(fd, buf, sizeof buf);
    return !close(fd) && n == 1 && buf[0] == value;
}

static int absent(int dir, const char *name)
{
    struct stat st;
    return fstatat(dir, name, &st, 0) == -1 && errno == ENOENT;
}

static long move(int from, const char *src, int to, const char *dst, unsigned flags)
{
    return syscall(SYS_renameat2, from, src, to, dst, flags);
}

static int same(int dir, const char *name, const struct stat *before)
{
    struct stat st;
    return !fstatat(dir, name, &st, 0) && st.st_dev == before->st_dev &&
        st.st_ino == before->st_ino;
}

#define F AT_FDCWD
int main(void)
{
    struct stat st;
    CHECK(getuid() == 0 && geteuid() == 0);
    CHECK(!stat("/", &st) && st.st_dev == 1 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist", &st) && st.st_dev == 25 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist/marker", &st) && st.st_dev == 25 && S_ISREG(st.st_mode) && st.st_size == 33);
    CHECK(getgid() == 0 && getegid() == 0);
    CHECK(nest("/persist/", 25));
    char leaf[253];
    memset(leaf, 'r', 252);
    leaf[252] = 0;
    /* 1792 + fff/ + 252 = 2048, one shorter = 2047. */
    CHECK(!mkdir(P "fff", 0700));
    int files = open(P "fff", O_RDONLY | O_DIRECTORY);
    CHECK(files >= 0 && put(F, P "file", 'F'));
    CHECK(!stat(P "file", &st));
    CHECK(move(F, P "file", files, leaf, 0) == -1 && errno == ENAMETOOLONG);
    CHECK(same(F, P "file", &st) && has(F, P "file", 'F') && absent(files, leaf));
    CHECK(move(F, P "file", files, leaf, RENAME_NOREPLACE) == -1 && errno == ENAMETOOLONG);
    CHECK(same(F, P "file", &st) && has(F, P "file", 'F') && absent(files, leaf));
    CHECK(!move(F, P "file", files, leaf + 1, RENAME_NOREPLACE));
    CHECK(absent(F, P "file") && same(files, leaf + 1, &st) && has(files, leaf + 1, 'F'));
    CHECK(!close(files));

    /* 1792 + t/ + 252 = 2046. Replace the same empty dst after shortening the child. */
    CHECK(!mkdir(P "t", 0700) && !mkdir(P "dst", 0700));
    int held = open(P "t", O_RDONLY | O_DIRECTORY);
    struct stat src, dst;
    CHECK(held >= 0 && put(held, leaf, 'T'));
    CHECK(!stat(P "t", &src) && !stat(P "dst", &dst));
    CHECK(!fstatat(held, leaf, &st, 0));
    CHECK(move(F, P "t", F, P "dst", RENAME_NOREPLACE) == -1 && errno == EEXIST);
    CHECK(move(F, P "t", F, P "dst", 0) == -1 && errno == ENAMETOOLONG);
    CHECK(same(F, P "t", &src) && same(F, P "dst", &dst));
    int old = open(P "t", O_RDONLY | O_DIRECTORY);
    int empty = open(P "dst", O_RDONLY | O_DIRECTORY);
    CHECK(old >= 0 && empty >= 0 && absent(empty, leaf));
    CHECK(same(old, leaf, &st) && has(old, leaf, 'T'));
    CHECK(same(held, leaf, &st) && has(held, leaf, 'T'));
    CHECK(!close(old) && !close(empty));
    CHECK(!move(held, leaf, held, leaf + 1, 0) && absent(held, leaf));
    CHECK(!move(F, P "t", F, P "dst", 0));
    CHECK(absent(F, P "t") && same(F, P "dst", &src));
    int moved = open(P "dst", O_RDONLY | O_DIRECTORY);
    CHECK(moved >= 0 && same(moved, leaf + 1, &st) && has(moved, leaf + 1, 'T'));
    CHECK(same(held, leaf + 1, &st) && has(held, leaf + 1, 'T'));
    CHECK(!close(moved) && !close(held));

    CHECK(!stat("/tmp", &st) && S_ISDIR(st.st_mode) && st.st_dev != 25);
    CHECK(nest("/tmp/", st.st_dev));
    CHECK(!mkdir("/tmp/" PREFIX "volatile-project", 0700));
    int ram = open("/tmp/" PREFIX "volatile-project", O_RDONLY | O_DIRECTORY);
    CHECK(ram >= 0 && put(ram, "short", 'R'));
    CHECK(!move(ram, "short", ram, leaf, 0));
    CHECK(absent(ram, "short") && has(ram, leaf, 'R') && !close(ram));
    static const char ok[] = "FORM RENAME OK\n";
    CHECK(write(STDOUT_FILENO, ok, sizeof ok - 1) == sizeof ok - 1);
    return 0;
}
