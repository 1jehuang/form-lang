/* Guest-only, single-file /init for a generated BTRCOW01 root. No libc,
 * interpreter or files from a host filesystem belong in its initramfs. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/stat.h>
#include <sys/syscall.h>

/* Linux x86-64; no host test should ever launch this executable. */
static long invoke(long nr, long a, long b, long c, long d, long e)
{
    register long r10 __asm__("r10") = d;
    register long r8 __asm__("r8") = e;
    __asm__ volatile ("syscall" : "+a" (nr) : "D" (a), "S" (b), "d" (c),
                      "r" (r10), "r" (r8) : "rcx", "r11", "memory", "cc");
    return nr;
}

#define CALL(n, a, b, c) invoke(SYS_##n, (long)(a), (long)(b), (long)(c), 0, 0)
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define OPEN(p) CALL(open, p, O_RDONLY, 0)
#define CREATE(p) CALL(open, p, O_RDWR | O_CREAT | O_EXCL, 0644)

static int same(const char *p, const char *q, int len)
{
    for (int i = 0; i < len; i++) if (p[i] != q[i]) return 0;
    return 1;
}

static int record(const char *path, char *data)
{
    long fd = OPEN(path);
    if (fd < 0 || CALL(read, fd, data, 34) != 33 || data[32] != '\n') return 0;
    for (int i = 0; i < 32; i++)
        if ((data[i] < '0' || data[i] > '9') && (data[i] < 'a' || data[i] > 'f')) return 0;
    return !CALL(close, fd, 0, 0);
}

static int mount_line(const char *path, const char *line, int size)
{
    char data[4096];
    long fd = OPEN(path), n = 0;
    if (fd < 0) return 0;
    while (n < (long)sizeof data) {
        long got = CALL(read, fd, data + n, sizeof data - n);
        if (got < 0) return 0;
        if (!got) break;
        n += got;
    }
    if (n == (long)sizeof data || CALL(close, fd, 0, 0)) return 0;
    int found = 0;
    for (long i = 0; i < n; i++) {
        if ((!i || data[i-1] == '\n') && n-i >= size && same(data+i, line, size)) found++;
        if (n-i >= 8 && same(data+i, "/persist", 8)) return 0;
    }
    return found == 1;
}

static int on_root(const char *path, int root)
{
    struct statx st;
    if (invoke(SYS_statx, AT_FDCWD, (long)path, 0, STATX_BASIC_STATS | STATX_MNT_ID, (long)&st))
        return 0;
    return st.stx_mnt_id == 1 && !st.stx_dev_major && st.stx_dev_minor == 1 &&
        !!(st.stx_attributes & STATX_ATTR_MOUNT_ROOT) == root;
}

static int test(void)
{
    /* The admitted root must give us Form's exact bounded geometry and
     * a fresh random marker before issuing even a namespace mutation. */
    unsigned long fs[15];
    char marker[34], expected[33], saved[34];
    CHECK(!CALL(statfs, "/", fs, 0));
    CHECK(fs[0] == 0x9123683e && fs[1] == 4096 && fs[2] == 960 && fs[5] == 32 && fs[7] == 1);
    CHECK(fs[3] == 960 && fs[4] == 960);
    CHECK(on_root("/", 1) && on_root("/marker", 0));
    CHECK(record("/marker", marker));
    CHECK(OPEN("/persist") == -ENOENT && OPEN("/tmp/volatile") == -ENOENT);
    CHECK(!CALL(statfs, "/marker", fs, 0) && fs[0] == 0x9123683e && fs[7] == 1);
    CHECK(!CALL(statfs, "/tmp", fs, 0) && fs[0] == 0x01021994);
    CHECK(!invoke(SYS_mount, (long)"proc", (long)"/proc", (long)"proc", 0, 0));
    static const char info[] = "1 1 0:1 / / rw,noatime - btrfs btrfs rw\n";
    static const char mounts[] = "btrfs / btrfs rw,noatime 0 0\n";
    CHECK(mount_line("/proc/self/mountinfo", info, sizeof info - 1));
    CHECK(mount_line("/proc/self/mounts", mounts, sizeof mounts - 1));
    for (int i = 0; i < 32; i++) expected[i] = marker[31-i];
    expected[32] = '\n';
    long fd = OPEN("/tmpfile");
    if (fd == -ENOENT) {
        fd = CREATE("/tmp/volatile");
        CHECK(fd >= 0 && CALL(write, fd, marker, 33) == 33 && !CALL(close, fd, 0, 0));
        CHECK(CALL(rename, "/tmp/volatile", "/leak", 0) == -EXDEV);
        CHECK(!CALL(mkdir, "/draft", 0755, 0));
        fd = CREATE("/draft/item");
        CHECK(fd >= 0 && CALL(write, fd, expected, 33) == 33);
        CHECK(CALL(rename, "/draft/item", "/tmp/lost", 0) == -EXDEV);
        /* Shares the literal prefix of /tmp but not its directory. */
        CHECK(!CALL(rename, "/draft/item", "/tmpfile", 0));
        CHECK(!CALL(rmdir, "/draft", 0, 0));
        CHECK(!CALL(fsync, fd, 0, 0) && !CALL(close, fd, 0, 0));
        CHECK(CALL(write, 1, "write ", 6) == 6);
    } else {
        CHECK(fd >= 0 && !CALL(close, fd, 0, 0));
        CHECK(CALL(write, 1, "cold ", 5) == 5);
    }
    CHECK(OPEN("/draft") == -ENOENT && OPEN("/leak") == -ENOENT);
    CHECK(on_root("/tmpfile", 0) && record("/tmpfile", saved) && same(expected, saved, 33));
    CHECK(!CALL(statfs, "/tmpfile", fs, 0) && fs[0] == 0x9123683e && fs[6] == 30);
    CHECK(CALL(write, 1, marker, 33) == 33 && CALL(write, 1, saved, 33) == 33);
    /* A zero exit publishes another snapshot in kExit. Report the
     * no-autosave status after fsync, and on the read-only cold boot. */
    return 7;
}

__attribute__((noreturn, force_align_arg_pointer)) void _start(void)
{
    CALL(exit_group, test(), 0, 0);
    __builtin_unreachable();
}
