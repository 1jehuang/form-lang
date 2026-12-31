/* Guest only. Include after the six-byte struct event in niri_desktop_probe.c. */
#ifndef NIRI_WEB_H
#define NIRI_WEB_H
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zlib.h>

/* Never open the destination for writing. Pin /tmp, create a new inode and
 * replace only after a complete write. Neither name comes from the stream. */
static int web_publish(const unsigned char *data, size_t size) {
    const char *pending = ".niri-web.pending", *page = "web.html";
    int tmp = open("/tmp", O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (tmp < 0) return 0;
    int fd = openat(tmp, pending, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) {
        close(tmp);
        return 0;
    }
    size_t pos = 0;
    while (pos < size) {
        ssize_t n = write(fd, data + pos, size - pos);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        pos += n;
    }
    int ok = !close(fd) && pos == size;
    if (ok) {
        struct stat st;
        int rc = fstatat(tmp, page, &st, AT_SYMLINK_NOFOLLOW);
        ok = (rc ? errno == ENOENT : S_ISREG(st.st_mode)) && !renameat(tmp, pending, tmp, page);
    }
    if (!ok) unlinkat(tmp, pending, 0);
    close(tmp);
    return ok;
}

/* Begin(length), canonical chunks of up to four bytes, end(CRC32).
 * Ordinary input may interleave. EOF before end publishes nothing. The CRC is
 * a framing check, not an authenticator. TLS is checked by the fetch VM. */
static int web_event(struct event e) {
    static unsigned char body[64 * 1024];
    static size_t size, used;
    static int active;
    uint32_t word = e.x | ((uint32_t)e.y << 16);
    if (!active && e.kind == 6 && !e.code && word <= sizeof body) {
        active = 1;
        size = word;
        used = 0;
        return 1;
    }
    if (!active) return 0;
    if (e.kind == 7 && used < size) {
        size_t n = size - used < 4 ? size - used : 4;
        if (e.code == n && (n == 4 || !(word >> (8 * n)))) {
            memcpy(body + used, &word, n);  /* x86-64 little endian */
            used += n;
            return 1;
        }
    }
    active = 0;
    if (e.kind != 8 || e.code || used != size || word != crc32(0, body, size)) return 0;
    /* A filesystem refusal must not terminate a live desktop. */
    if (!web_publish(body, size)) fputs("web import not saved\n", stderr);
    return 1;
}
#endif
