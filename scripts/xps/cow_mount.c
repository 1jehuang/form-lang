/* Disposable Form guest only. Failure status identifies the CHECK line. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <linux/mount.h>
#include <linux/openat2.h>
#include <stdint.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ROOT 0x80000001ULL
#define PROC 0x80000002ULL
#define DEV  0x80000003ULL
#define SHM  0x80000004ULL
#define PTS  0x80000008ULL
#define VOL  0x80000019ULL
#define MAGIC 0x9123683eU

static int metadata(int fd, const char *path, unsigned dev, int dir, unsigned mask)
{
    struct statx x = {0};
    if (syscall(SYS_statx, fd, path, *path ? 0 : AT_EMPTY_PATH,
                STATX_BASIC_STATS | mask, &x)) return 0;
    return x.stx_mask == (STATX_BASIC_STATS | mask) && !x.stx_dev_major &&
        x.stx_dev_minor == dev && x.stx_mnt_id == (mask == 0x1000 ? dev : 0x80000000ULL + dev) &&
        (x.stx_attributes_mask & STATX_ATTR_MOUNT_ROOT) &&
        !!(x.stx_attributes & STATX_ATTR_MOUNT_ROOT) == dir &&
        (dir ? S_ISDIR(x.stx_mode) : S_ISREG(x.stx_mode) && x.stx_size == 33);
}

static int space(const struct statfs *s, unsigned used)
{
    return s->f_type == MAGIC && s->f_bsize == 4096 && s->f_blocks == 960 &&
        s->f_bfree == 960 - used && s->f_bavail == 960 - used &&
        s->f_files == 32 && s->f_ffree == 31 - !!used;
}

static int once(const char *path, const char *prefix, const char *suffix)
{
    char buf[8192];
    int fd = open(path, O_RDONLY), count = 0;
    if (fd < 0) return 0;
    size_t n = 0;
    while (n < sizeof buf - 1) {
        ssize_t got = read(fd, buf + n, sizeof buf - 1 - n);
        if (got <= 0) {
            if (got < 0) count = -1;
            break;
        }
        n += got;
    }
    if (close(fd) || count < 0 || n == sizeof buf - 1) return 0;
    buf[n] = 0;
    char *save;
    for (char *p = strtok_r(buf, "\n", &save); p; p = strtok_r(NULL, "\n", &save)) {
        if (strncmp(p, prefix, strlen(prefix))) continue;
        p += strlen(prefix);
        if (*suffix && !strncmp(p, " shared:", 8)) {
            p += 8;
            size_t digits = strspn(p, "0123456789");
            if (!digits) return 0;
            p += digits;
        }
        if (!strcmp(p, suffix)) ++count;
    }
    return count == 1;
}

static int mount_record(int fd)
{
    uint64_t mem[256] = {0};
    struct statmount *p = (void *)mem;
    struct mnt_id_req r = {.size = sizeof r, .param = 0x127f};
    if (fd >= 0) r.mnt_fd = fd;
    else r.mnt_id = VOL;
    if (syscall(SYS_statmount, &r, p, sizeof mem, fd >= 0 ? STATMOUNT_BY_FD : 0)) return 0;
#define FIELD(key, text) (p->key && (size_t)p->key + sizeof(text) <= p->size - sizeof *p && \
                          !memcmp(p->str + p->key, text, sizeof(text)))
    return p->size > sizeof *p && p->size <= sizeof mem && p->mask == r.param &&
        p->mnt_id == VOL && p->mnt_parent_id == ROOT && p->mnt_id_old == 25 &&
        p->mnt_parent_id_old == 1 && !p->sb_dev_major && p->sb_dev_minor == 25 &&
        p->sb_magic == MAGIC && FIELD(mnt_point, "/persist") && FIELD(mnt_root, "/") &&
        FIELD(fs_type, "btrfs") && FIELD(sb_source, "form-persist");
#undef FIELD
}

int main(void)
{
    struct stat st;
    struct statfs fs;
    CHECK(!stat("/", &st) && st.st_dev == 1 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist", &st) && st.st_dev == 25 && S_ISDIR(st.st_mode));
    CHECK(!stat("/persist/marker", &st) && st.st_dev == 25 && S_ISREG(st.st_mode) && st.st_size == 33);
    int root = open("/", O_RDONLY | O_DIRECTORY);
    CHECK(root >= 0);
    int dir = open("/persist", O_RDONLY | O_DIRECTORY);
    CHECK(dir >= 0);
    struct open_how how = {.resolve = RESOLVE_NO_XDEV};
#define OPEN(d, name) syscall(SYS_openat2, d, name, &how, sizeof how)
    CHECK(OPEN(root, "persist/marker") == -1 && errno == EXDEV);
    CHECK(OPEN(dir, "..") == -1 && errno == EXDEV);
    int marker = OPEN(dir, "marker");
    CHECK(marker >= 0);
    CHECK(metadata(root, "/", 1, 1, 0x1000));
    CHECK(metadata(root, "/", 1, 1, 0x4000));
    CHECK(metadata(root, "/persist", 25, 1, 0x1000));
    CHECK(metadata(root, "/persist", 25, 1, 0x4000));
    CHECK(metadata(root, "/persist/marker", 25, 0, 0x1000));
    CHECK(metadata(root, "/persist/marker", 25, 0, 0x4000));
    CHECK(metadata(marker, "", 25, 0, 0x1000));
    CHECK(metadata(marker, "", 25, 0, 0x4000));
    CHECK(!statfs("/persist", &fs) && space(&fs, 0));
    CHECK(!fstatfs(marker, &fs) && space(&fs, 0));
    /* The raw newc guest starts with a bare /proc directory. Activate
       the guest view only after verifying the two Form mount identities. */
    CHECK(stat("/proc/self/mountinfo", &st) == -1 && errno == ENOENT);
    CHECK(!syscall(SYS_mount, "proc", "/proc", "proc", 0UL, NULL));
    CHECK(once("/proc/self/mountinfo", "25 1 0:25 / /persist rw,noatime", " - btrfs form-persist rw"));
    CHECK(once("/proc/self/mounts", "form-persist /persist btrfs rw,noatime 0 0", ""));
    CHECK(once("/proc/filesystems", "\tbtrfs", ""));
    CHECK(mount_record(dir));
    CHECK(mount_record(-1));
    /* Raw root boots also expose /dev, /dev/shm and /dev/pts. Other
       optional API mounts have not been activated by this init. */
    static const uint64_t forward[] = {ROOT, PROC, DEV, SHM, PTS, VOL};
    static const uint64_t reverse[] = {VOL, PTS, SHM, DEV, PROC, ROOT};
    uint64_t ids[8] = {0};
    struct mnt_id_req r = {.size = sizeof r, .mnt_id = LSMT_ROOT};
#define LIST(flags) syscall(SYS_listmount, &r, ids, sizeof ids / sizeof *ids, flags)
    CHECK(LIST(0) == 6 && !memcmp(ids, forward, sizeof forward));
    CHECK(LIST(1) == 6 && !memcmp(ids, reverse, sizeof reverse));
    r.mnt_id = ROOT;
    CHECK(LIST(0) == 5 && !memcmp(ids, forward + 1, 5 * sizeof *ids));
    r.param = PROC;
    CHECK(LIST(0) == 4 && !memcmp(ids, forward + 2, 4 * sizeof *ids));
    CHECK(LIST(1) == 0);
    r.param = PTS;
    CHECK(LIST(0) == 1 && ids[0] == VOL);
    r.param = VOL;
    CHECK(LIST(1) == 4 && !memcmp(ids, reverse + 1, 4 * sizeof *ids));
    CHECK(LIST(0) == 0);
    r.param = 0;
    r.mnt_id = VOL;
    CHECK(LIST(0) == 0);
    CHECK(LIST(1) == 0);
    CHECK(!close(marker));
    CHECK(!close(dir));
    CHECK(!close(root));

    int fd = open("/persist", O_TMPFILE | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0);
    CHECK(!fstat(fd, &st) && st.st_dev == 25 && S_ISREG(st.st_mode) && !st.st_nlink);
    CHECK(!close(fd));
    const char path[] = "/persist/check";
    static const char data[4097] = {1};
    fd = open(path, O_CREAT | O_EXCL | O_RDWR, 0600);
    CHECK(fd >= 0);
    int failure = 0;
    if (write(fd, data, sizeof data) != sizeof data) failure = __LINE__;
    else if (statfs("/persist", &fs) || !space(&fs, 2)) failure = __LINE__;
    else if (fstatfs(fd, &fs) || !space(&fs, 2)) failure = __LINE__;
    else if (ftruncate(fd, 512 * 4096 + 1) || fstatfs(fd, &fs) || !space(&fs, 513)) failure = __LINE__;
    else if (ftruncate(fd, 960 * 4096) || statfs(path, &fs) || !space(&fs, 960)) failure = __LINE__;
    CHECK(!unlink(path));
    CHECK(!fstat(fd, &st) && st.st_dev == 25);
    CHECK(!close(fd));
    if (failure) return failure;
    CHECK(stat(path, &st) == -1 && errno == ENOENT);
    CHECK(!statfs("/persist", &fs) && space(&fs, 0));
    /* An unnamed replacement must remain detached after EFBIG. Shrink
       the same inode to the exact limit and publish it without copying. */
    fd = open("/persist", O_TMPFILE | O_RDWR, 0600);
    CHECK(fd >= 0 && !ftruncate(fd, 960 * 4096 + 1));
    CHECK(linkat(fd, "", AT_FDCWD, path, AT_EMPTY_PATH) == -1 && errno == EFBIG);
    CHECK(stat(path, &st) == -1 && errno == ENOENT);
    CHECK(!fstat(fd, &st) && !st.st_nlink);
    CHECK(!ftruncate(fd, 960 * 4096));
    CHECK(!linkat(fd, "", AT_FDCWD, path, AT_EMPTY_PATH));
    CHECK(!statfs(path, &fs) && space(&fs, 960));
    CHECK(!unlink(path) && !close(fd));
    CHECK(!statfs("/persist", &fs) && space(&fs, 0));
    const char ok[] = "FORM BTRFS MOUNT OK\n";
    CHECK(write(1, ok, sizeof ok - 1) == sizeof ok - 1);
    return 0;
}
