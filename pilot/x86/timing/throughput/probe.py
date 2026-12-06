"""Run the pinned Linux/x86-64 AVX2 dependency sweep, replacing CSV on success."""
import os
from pathlib import Path
import subprocess
import tempfile

CHAINS = (1, 2, 3, 4, 5, 6, 8, 10, 12, 15)
CPUS = (0, 4, 12)
REPEATS = 9


def assembly():
    lines = ['.text']
    for n in CHAINS:
        lines += [f'.globl kernel{n}', f'kernel{n}:', 'vpcmpeqd %ymm15,%ymm15,%ymm15']
        for r in range(n):
            lines.append(f'vpxor %ymm{r},%ymm{r},%ymm{r}')
        lines += ['.p2align 6', '1:']
        for i in range(120):
            r = i % n
            lines.append(f'vpaddq %ymm15,%ymm{r},%ymm{r}')
        lines += ['dec %edi', 'jnz 1b', 'vzeroupper', 'ret']
    return '\n'.join(lines + ['.section .note.GNU-stack,"",@progbits', ''])


def pmu(cpu):
    for device in Path('/sys/bus/event_source/devices').glob('cpu_*'):
        for span in (device / 'cpus').read_text().strip().split(','):
            bounds = list(map(int, span.split('-')))
            if bounds[0] <= cpu <= bounds[-1]:
                return int((device / 'type').read_text())
    raise ValueError(f'No PMU for CPU {cpu}')


HARNESS = r'''
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
DECLARATIONS
static void (*const kernels[])(int) = {FUNCTIONS};
static const int chains[] = {CHAINS};
int main(int argc, char **argv) {
    if (argc != 4) return 1;
    int cpu = atoi(argv[1]), repeats = atoi(argv[3]);
    cpu_set_t mask;
    CPU_ZERO(&mask); CPU_SET(cpu, &mask);
    if (sched_setaffinity(0, sizeof(mask), &mask)) { perror("affinity"); return 2; }
    struct perf_event_attr attr = {
        .type = PERF_TYPE_HARDWARE, .size = sizeof(attr),
        .config = ((uint64_t)atoi(argv[2]) << 32) | PERF_COUNT_HW_CPU_CYCLES,
        .exclude_kernel = 1, .exclude_hv = 1, .disabled = 1, .pinned = 1,
        .read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    };
    int fd = syscall(SYS_perf_event_open, &attr, 0, cpu, -1, PERF_FLAG_FD_CLOEXEC);
    if (fd < 0) { perror("perf_event_open"); return 3; }
    const int count = sizeof(chains)/sizeof(*chains), iterations = 100000;
    for (int k=0; k<count; ++k) kernels[k](iterations);
    for (int r=0; r<repeats; ++r) for (int j=0; j<count; ++j) {
        int k = (j + r) % count;
        uint64_t before[3], after[3];
        kernels[k](10000);
        if (read(fd,before,sizeof(before)) != sizeof(before) || ioctl(fd,PERF_EVENT_IOC_ENABLE,0)) return 4;
        kernels[k](iterations);
        if (ioctl(fd,PERF_EVENT_IOC_DISABLE,0) || read(fd,after,sizeof(after)) != sizeof(after)) return 5;
        for (int i=0; i<3; ++i) after[i] -= before[i];
        if (!after[0] || !after[1] || after[1] != after[2] || sched_getcpu()!=cpu) {
            fprintf(stderr,"Invalid PMU sample cpu=%d round=%d chains=%d\n",cpu,r,chains[k]); return 6;
        }
        printf("%d,%d,%d,%llu,%d\n",cpu,chains[k],r,(unsigned long long)after[0],iterations*120);
    }
}
'''


def main():
    harness = HARNESS.replace('DECLARATIONS', '\n'.join(f'extern void kernel{n}(int);' for n in CHAINS))
    harness = harness.replace('FUNCTIONS', ','.join(f'kernel{n}' for n in CHAINS))
    harness = harness.replace('CHAINS', ','.join(map(str, CHAINS)))
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as temp:
        path = Path(temp)
        (path/'main.c').write_text(harness)
        (path/'kernel.S').write_text(assembly())
        subprocess.run(['cc', '-O2', 'main.c', 'kernel.S', '-o', 'probe'], cwd=path, check=True)
        rows = ['cpu,chains,repeat,cycles,adds\n']
        for cpu in CPUS:
            rows.append(subprocess.check_output([path/'probe', str(cpu), str(pmu(cpu)), str(REPEATS)], text=True))
        Path(__file__).with_name('samples.csv').write_text(''.join(rows))


if __name__ == '__main__':
    main()
