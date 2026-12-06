#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <linux/perf_event.h>
#include <sched.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Report failures as data, without requesting any elevated privileges. */
static int fail(const char *stage) {
    printf("{\"status\":\"error\",\"stage\":\"%s\",\"errno\":%d}\n", stage, errno);
    return 0;
}
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    int cpu = atoi(argv[1]);
    if (cpu < 0 || cpu >= CPU_SETSIZE) return 2;
    cpu_set_t mask;
    CPU_ZERO(&mask);
    CPU_SET(cpu, &mask);
    if (sched_setaffinity(0, sizeof(mask), &mask)) return fail("affinity");
    struct perf_event_attr a = {
        .size = sizeof(a), .type = PERF_TYPE_HARDWARE,
        .config = (strtoull(argv[2], NULL, 10) << 32) | PERF_COUNT_HW_CPU_CYCLES,
        .exclude_kernel = 1, .exclude_hv = 1, .disabled = 1,
        .read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    };
    int fd = syscall(SYS_perf_event_open, &a, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
    if (fd < 0) return fail("perf_event_open");
    if (ioctl(fd, PERF_EVENT_IOC_ENABLE, 0)) return fail("enable");
    volatile uint64_t value = 1;
    for (unsigned i = 0; i < 1000000; i++) value = value * 3 + 1;
    if (ioctl(fd, PERF_EVENT_IOC_DISABLE, 0)) return fail("disable");
    uint64_t data[3];
    ssize_t n = read(fd, data, sizeof(data));
    if (n < 0) return fail("read");
    if (n != sizeof(data)) { puts("{\"status\":\"short_read\"}"); return 0; }
    printf("{\"status\":\"%s\",\"cycles\":%" PRIu64 ",\"enabled_ns\":%" PRIu64
           ",\"running_ns\":%" PRIu64 "}\n",
           data[0] && data[2] && data[2] <= data[1] ? "counted" : "invalid_count",
           data[0], data[1], data[2]);
    close(fd);
}
