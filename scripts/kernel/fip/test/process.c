/* Test only: /pipe {single|batch|idle|fail} FILE
 * Immutable 65536-byte file ending in 90. Inherited private mapping,
 * no physical sharing assumed. 100000 round trips or groups of up to
 * 64 (throughput, not synchronous latency). Idle: setup only. Fail:
 * corrupt the last reply so both endpoints finish without a blocked peer.
 */
#define _POSIX_C_SOURCE 200809L
#include <fcntl.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

enum { SIZE = 65536, COUNT = 100000, GROUP = 64 };
typedef struct { uint64_t seq, len; } Descriptor;
_Static_assert(sizeof(Descriptor) == 16, "descriptor layout");

static void check(int ok) {
    if (!ok) _exit(1);
}

static void transfer(int fd, Descriptor *data, size_t n, int send) {
    unsigned char *p = (unsigned char *)data;
    size_t left = n * sizeof(*data);
    while (left) {
        ssize_t k = send ? write(fd, p, left) : read(fd, p, left);
        check(k > 0 && (size_t)k <= left);
        left -= (size_t)k;
        p += k;
    }
}

int main(int argc, char **argv) {
    check(argc == 3);
    int batch = !strcmp(argv[1], "batch");
    int idle = !strcmp(argv[1], "idle");
    int fail = !strcmp(argv[1], "fail");
    check(batch || idle || fail || !strcmp(argv[1], "single"));
    unsigned count = idle ? 0 : COUNT, width = batch ? GROUP : 1;
    int fd = open(argv[2], O_RDONLY);
    struct stat st;
    check(fd >= 0 && fstat(fd, &st) == 0 && st.st_size == SIZE);
    const volatile unsigned char *page = mmap(NULL, SIZE, PROT_READ, MAP_PRIVATE, fd, 0);
    check(page != MAP_FAILED && close(fd) == 0);
    int req[2], rep[2];
    check(pipe(req) == 0 && pipe(rep) == 0);
    pid_t pid = fork();
    check(pid >= 0);
    int child = pid == 0;
    check(close(req[child]) == 0 && close(rep[!child]) == 0);
    int in = child ? req[0] : rep[0], out = child ? rep[1] : req[1];
    check(page[SIZE - 1] == 90);
    Descriptor d[GROUP];
    int valid = 1;
    for (unsigned base = 0; base < count; base += width) {
        unsigned n = count - base < width ? count - base : width;
        if (!child) {
            for (unsigned i = 0; i < n; ++i)
                d[i] = (Descriptor){base + i + 1, SIZE};
            transfer(out, d, n, 1);
        }
        transfer(in, d, n, 0);
        for (unsigned i = 0; i < n; ++i) {
            valid &= d[i].seq == base + i + 1 && d[i].len == SIZE;
            if (!child) valid &= page[SIZE - 1] == 90;
        }
        if (child) {
            check(valid);
            if (fail && base + n == count) d[n - 1].seq = 0;
            transfer(out, d, n, 1);
        }
    }
    check(close(in) == 0 && close(out) == 0);
    if (!child) {
        int status;
        check(waitpid(pid, &status, 0) == pid && WIFEXITED(status) && WEXITSTATUS(status) == 0);
    }
    _exit(!valid);
}
