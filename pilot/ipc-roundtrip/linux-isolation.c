/* Negative control for the Linux isolation prerequisite, outside the benchmark.
 * A stays alive while B writes to A's private page, which B has unmapped. */
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(void) {
    long size = sysconf(_SC_PAGESIZE);
    if (size <= 0) return 1;
    volatile uint8_t *p = mmap(NULL, (size_t)size, PROT_READ | PROT_WRITE,
                               MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if ((void *)p == MAP_FAILED) return 1;
    *p = 0x5a;
    pid_t child = fork();
    if (child < 0) return 1;
    if (!child) {
        struct rlimit zero = {0, 0};
        if (setrlimit(RLIMIT_CORE, &zero) || munmap((void *)p, (size_t)size)) _exit(2);
        *p = 0xa5;
        _exit(3);
    }
    int status;
    pid_t done;
    do { done = waitpid(child, &status, 0); } while (done < 0 && errno == EINTR);
    if (done != child || !WIFSIGNALED(status) || WTERMSIG(status) != SIGSEGV || *p != 0x5a)
        return 1;
    puts("isolation: peer write faulted and owner byte unchanged");
    return 0;
}
