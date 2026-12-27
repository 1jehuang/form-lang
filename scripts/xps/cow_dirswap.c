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
#define A P "a"
#define B P "bb"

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

static int layout(int held, const char *name, char value, int swapped)
{
    int left = open(swapped ? B : A, O_RDONLY | O_DIRECTORY);
    int right = open(swapped ? A : B, O_RDONLY | O_DIRECTORY);
    struct stat st;
    return left >= 0 && right >= 0 && has(left, "same", 'a') &&
        has(right, "same", 'b') && has(held, "same", 'a') &&
        has(left, name, value) && has(held, name, value) &&
        !fstatat(left, "sub", &st, 0) && S_ISDIR(st.st_mode) &&
        absent(right, "sub") && (!swapped || absent(right, name)) &&
        !close(left) && !close(right);
}

static long exchange(const char *other)
{
    return syscall(SYS_renameat2, AT_FDCWD, A, AT_FDCWD, other, RENAME_EXCHANGE);
}

int main(void)
{
    struct stat st;
    CHECK(getuid() == 0 && geteuid() == 0);
    CHECK(!stat("/", &st) && st.st_dev == 1 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist", &st) && st.st_dev == 25 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist/marker", &st) && st.st_dev == 25 && S_ISREG(st.st_mode) && st.st_size == 33);
    CHECK(getgid() == 0 && getegid() == 0);
    CHECK(nest("/persist/", 25));
    CHECK(!mkdir(A, 0700) && !mkdir(B, 0700) && !mkdir(A "/sub", 0700));
    int held = open(A, O_RDONLY | O_DIRECTORY);
    CHECK(held >= 0);
    CHECK(put(held, "same", 'a') && put(AT_FDCWD, B "/same", 'b'));
    char name[254];
    memset(name, 'x', 253);
    name[253] = 0;
    CHECK(put(held, name, 'L'));
    CHECK(layout(held, name, 'L', 0));
    /* 1792 + a/ + 253 = 2047, bb/ gives 2048. */
    CHECK(exchange(B) == -1 && errno == ENAMETOOLONG);
    CHECK(layout(held, name, 'L', 0));
    CHECK(exchange(A "/sub") == -1 && errno == EINVAL);
    CHECK(layout(held, name, 'L', 0));
    CHECK(!unlinkat(held, name, 0) && absent(held, name));
    name[252] = 0;
    CHECK(put(held, name, 'S'));
    CHECK(layout(held, name, 'S', 0));
    CHECK(!exchange(B));
    CHECK(layout(held, name, 'S', 1));
    CHECK(!close(held));
    static const char ok[] = "FORM DIRSWAP OK\n";
    CHECK(write(STDOUT_FILENO, ok, sizeof ok - 1) == sizeof ok - 1);
    return 0;
}
