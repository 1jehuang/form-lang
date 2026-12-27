#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/xattr.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define REPORT "/persist/report"
#define DESK "/persist/desk"
#define DRAFT DESK "/draft"
#define SOURCE "/etc/form-attribute"
static const unsigned char raw[] = {0, 1, 255, 10};

static int token(const char *s)
{
    /* The file and xattr contain exactly 33 bytes, with no trailing NUL. */
    for (int i = 0; i < 32; ++i)
        if (!(s[i] >= '0' && s[i] <= '9') && !(s[i] >= 'a' && s[i] <= 'f'))
            return 0;
    return s[32] == '\n';
}

static int load(const char *path, char *buf, size_t n)
{
    int fd = open(path, O_RDONLY | O_NOFOLLOW);
    if (fd < 0) return 0;
    char extra;
    int ok = read(fd, buf, n) == (ssize_t)n && read(fd, &extra, 1) == 0;
    return !close(fd) && ok;
}

/* Match the complete list without depending on enumeration order. */
static int names(const char *path, unsigned expected)
{
    static const char *const keys[] = {"user.note", "user.raw", "user.empty", "user.project"};
    char buf[64];
    ssize_t n = listxattr(path, NULL, 0);
    if (n <= 1 || n > (ssize_t)sizeof buf ||
        listxattr(path, buf, n - 1) != -1 || errno != ERANGE ||
        listxattr(path, buf, n) != n) return 0;
    for (ssize_t pos = 0; pos < n;) {
        unsigned i = 0;
        for (; i < 4; ++i) {
            size_t len = strlen(keys[i]) + 1;
            if ((expected & (1u << i)) && len <= (size_t)(n - pos) &&
                !memcmp(buf + pos, keys[i], len)) {
                expected &= ~(1u << i);
                pos += len;
                break;
            }
        }
        if (i == 4) return 0;
    }
    return !expected;
}

static int inspect(int edited, char *note)
{
    struct stat st;
    char line[5], project[33];
    unsigned char data[4];
    CHECK(!lstat(REPORT, &st) && st.st_dev == 25 && st.st_mode == (S_IFREG | 0644) && st.st_size == 5);
    CHECK(load(REPORT, line, 5) && !memcmp(line, "line\n", 5));
    CHECK(!lstat(DESK, &st) && st.st_dev == 25 && st.st_mode == (S_IFDIR | 0755));
    CHECK(names(REPORT, edited ? 3 : 7));
    CHECK(names(DESK, 8));
    CHECK(getxattr(REPORT, "user.note", NULL, 0) == 33);
    CHECK(getxattr(REPORT, "user.note", note, 32) == -1 && errno == ERANGE);
    CHECK(getxattr(REPORT, "user.note", note, 33) == 33 && token(note));
    CHECK(getxattr(DESK, "user.project", project, 33) == 33 && !memcmp(project, note, 33));
    CHECK(getxattr(REPORT, "user.raw", data, 4) == 4 && !memcmp(data, raw, 4));
    if (edited) {
        CHECK(getxattr(REPORT, "user.empty", data, 4) == -1 && errno == ENODATA);
    } else {
        CHECK(getxattr(REPORT, "user.empty", data, 4) == 0);
    }
    return 0;
}

static int limits(int packed, int reader);

int main(int argc, char **argv)
{
    struct stat st;
    char marker[33], next[33], note[33];
    CHECK(argc == 2 && getuid() == 0 && geteuid() == 0);
    CHECK(!stat("/", &st) && st.st_dev == 1 && S_ISDIR(st.st_mode));
    CHECK(!lstat("/persist", &st) && st.st_dev == 25 && S_ISDIR(st.st_mode));
    CHECK(!lstat("/persist/marker", &st) && st.st_dev == 25 && S_ISREG(st.st_mode) && st.st_size == 33);
    CHECK(load("/persist/marker", marker, 33) && token(marker));
    if (!strcmp(argv[1], "maximum")) return limits(0, 0);
    if (!strcmp(argv[1], "maximum-read")) return limits(0, 1);
    if (!strcmp(argv[1], "packed")) return limits(1, 0);
    if (!strcmp(argv[1], "packed-read")) return limits(1, 1);
    int create = !strcmp(argv[1], "write"), edit = !strcmp(argv[1], "edit");
    int verify = !strcmp(argv[1], "verify");
    CHECK(create || edit || verify || !strcmp(argv[1], "read"));
    if (!create) {
        int rc = inspect(verify, note);
        if (rc) return rc;
        if (!edit) {
            CHECK(lstat(SOURCE, &st) == -1 && errno == ENOENT);
            CHECK(write(STDOUT_FILENO, note, 33) == 33);
            return 0;
        }
    }
    CHECK(load(SOURCE, next, 33) && token(next));
    CHECK(!edit || memcmp(next, note, 33));
    if (create) {
        unsigned char check[sizeof raw];
        CHECK(!mkdir(DESK, 0755));
        int fd = open(DRAFT, O_RDWR | O_CREAT | O_EXCL, 0644);
        CHECK(fd >= 0);
        CHECK(write(fd, "line\n", 5) == 5);
        CHECK(!setxattr(DRAFT, "user.empty", "", 0, XATTR_CREATE));
        CHECK(!fsetxattr(fd, "user.raw", raw, sizeof raw, XATTR_CREATE));
        CHECK(lstat(REPORT, &st) == -1 && errno == ENOENT);
        CHECK(!rename(DRAFT, REPORT));
        CHECK(lstat(DRAFT, &st) == -1 && errno == ENOENT);
        CHECK(fgetxattr(fd, "user.raw", check, sizeof check) == (ssize_t)sizeof raw);
        CHECK(!memcmp(check, raw, sizeof raw));
        CHECK(!close(fd));
    }
    int flags = edit ? XATTR_REPLACE : XATTR_CREATE;
    CHECK(!setxattr(REPORT, "user.note", next, 33, flags));
    CHECK(!setxattr(DESK, "user.project", next, 33, flags));
    if (edit) CHECK(!removexattr(REPORT, "user.empty"));
    int rc = inspect(edit, note);
    if (rc) return rc;
    CHECK(!memcmp(note, next, 33));
    return 0;
}

/* A full leaf and a maximum value need different generations. Keep the
 * same eight keys across the resize. Only readers return the challenge. */
static int limits(int packed, int reader)
{
    const char *path = "/persist/marker";
    char key[256] = "user.", small[] = "user.a", names[256 + 7 * 7];
    unsigned char input[4097] = {0}, out[4096];
    ssize_t n = packed ? 33 : 4096;
    memset(key + 5, 'x', 250);
    if (!reader) {
        CHECK(load(SOURCE, (char *)input, n));
        CHECK(!setxattr(path, key, input, n, packed ? XATTR_REPLACE : XATTR_CREATE));
        if (!packed) {
            for (unsigned char i = 0; i < 7; ++i) {
                small[5] = 'a' + i;
                CHECK(!setxattr(path, small, &i, 1, XATTR_CREATE));
            }
        }
    } else {
        struct stat st;
        CHECK(lstat(SOURCE, &st) == -1 && errno == ENOENT);
    }
    /* An overlong replacement must not clobber the old value. Check that
     * the ninth attribute fails even on a different inode in a full tree. */
    CHECK(setxattr(path, key, input, sizeof input, XATTR_REPLACE) == -1 && errno == ENOSPC);
    const char *other = packed ? "/persist/f30" : path;
    CHECK(setxattr(other, "user.ninth", "9", 1, XATTR_CREATE) == -1 && errno == ENOSPC);
    CHECK(getxattr(other, "user.ninth", NULL, 0) == -1 && errno == ENODATA);
    CHECK(listxattr(path, NULL, 0) == (ssize_t)sizeof names);
    CHECK(listxattr(path, names, sizeof names - 1) == -1 && errno == ERANGE);
    CHECK(listxattr(path, names, sizeof names) == (ssize_t)sizeof names);
    unsigned seen = 0;
    for (size_t pos = 0; pos < sizeof names;) {
        size_t avail = sizeof names - pos;
        if (avail >= sizeof key && !memcmp(names + pos, key, sizeof key)) {
            pos += sizeof key;
            seen |= 128;
        } else {
            CHECK(avail >= sizeof small && !memcmp(names + pos, "user.", 5) && !names[pos + 6]);
            int bit = names[pos + 5] - 'a';
            CHECK(bit >= 0 && bit < 7);
            seen |= 1u << bit;
            pos += sizeof small;
        }
    }
    CHECK(seen == 255);
    CHECK(getxattr(path, key, NULL, 0) == n);
    CHECK(getxattr(path, key, out, n - 1) == -1 && errno == ERANGE);
    CHECK(getxattr(path, key, out, n) == n);
    for (int i = 0; i < 7; ++i) {
        unsigned char byte;
        small[5] = 'a' + i;
        CHECK(getxattr(path, small, &byte, 1) == 1 && byte == i);
    }
    if (reader) CHECK(write(STDOUT_FILENO, out, n) == n);
    else CHECK(!memcmp(input, out, n));
    return 0;
}
