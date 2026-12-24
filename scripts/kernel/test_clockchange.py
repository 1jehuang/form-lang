"""Fixed-epoch timerfd clocks, cancel-on-set flags and plan regressions."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from mutation_plan import check_dispatch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/timerfd.h>
#include <time.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define ERROR(x, e) CHECK((x) == -1 && errno == (e))
int main(void) {
    const int flags = TFD_NONBLOCK | TFD_CLOEXEC;
    const int cancel = TFD_TIMER_CANCEL_ON_SET;
    const int both = TFD_TIMER_ABSTIME | cancel;
    const int clocks[] = {CLOCK_REALTIME, CLOCK_MONOTONIC, CLOCK_BOOTTIME};
    ERROR(timerfd_create(-1, flags), EINVAL);
    ERROR(timerfd_create(CLOCK_PROCESS_CPUTIME_ID, flags), EINVAL);
    ERROR(timerfd_create(CLOCK_REALTIME, flags | 1), EINVAL);
    int fds[3];
    for (int i = 0; i < 3; ++i) {
        fds[i] = timerfd_create(clocks[i], flags);
        CHECK(fds[i] >= 0);
    }
    for (int i = 0; i < 3; ++i) {
        int fd = fds[i];
        struct pollfd p = {fd, POLLIN, 0};
        struct itimerspec far = {.it_value = {INT64_MAX, 999999999}}, old, cur, off = {0};
        uint64_t count;
        CHECK(!timerfd_settime(fd, both, &far, &old));
        CHECK(!old.it_value.tv_sec && !old.it_value.tv_nsec);
        ERROR(timerfd_settime(fd, 4, &off, NULL), EINVAL);
        ERROR(timerfd_settime(fd, -1, &off, NULL), EINVAL);
        struct itimerspec bad = {.it_value = {-1, 0}};
        ERROR(timerfd_settime(fd, both, &bad, NULL), EINVAL);
        bad.it_value = (struct timespec){0, -1};
        ERROR(timerfd_settime(fd, both, &bad, NULL), EINVAL);
        bad.it_value = (struct timespec){0, 1000000000};
        ERROR(timerfd_settime(fd, both, &bad, NULL), EINVAL);
        bad = off;
        bad.it_interval.tv_sec = -1;
        ERROR(timerfd_settime(fd, both, &bad, NULL), EINVAL);
        struct timespec now;
        CHECK(!clock_gettime(clocks[i], &now));
        CHECK(!timerfd_gettime(fd, &cur));
        CHECK(cur.it_value.tv_sec >= 9223372036LL - now.tv_sec - 20);
        CHECK(cur.it_value.tv_sec <= 9223372036LL - now.tv_sec + 1);
        CHECK(!poll(&p, 1, 0));
        ERROR(read(fd, &count, sizeof count), EAGAIN);
        CHECK(!timerfd_settime(fd, both, &off, &old));
        CHECK(old.it_value.tv_sec > 1000000000);
        CHECK(!timerfd_gettime(fd, &cur) && !cur.it_value.tv_sec && !cur.it_value.tv_nsec);
        struct itimerspec rel = {.it_value = {120, 0}};
        CHECK(!timerfd_settime(fd, cancel, &rel, NULL));
        CHECK(!timerfd_gettime(fd, &cur));
        CHECK(cur.it_value.tv_sec > 100 && cur.it_value.tv_sec <= 120);
        struct itimerspec abs = {0};
        CHECK(!clock_gettime(clocks[i], &abs.it_value));
        abs.it_value.tv_sec += 120;
        CHECK(!timerfd_settime(fd, both, &abs, NULL));
        CHECK(!timerfd_gettime(fd, &cur));
        CHECK(cur.it_value.tv_sec > 100 && cur.it_value.tv_sec <= 120);
        if (!i) abs.it_value.tv_sec -= 121;
        else abs.it_value = (struct timespec){0, 1};
        CHECK(!timerfd_settime(fd, both, &abs, NULL));
        CHECK(poll(&p, 1, 2000) == 1 && p.revents == POLLIN);
        CHECK(read(fd, &count, sizeof count) == sizeof count && count == 1);
        ERROR(read(fd, &count, sizeof count), EAGAIN);
        CHECK(!close(fd));
    }
    puts("timerfd clocks ok");
    return 0;
}
'''


class ClockChange(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        output = subprocess.check_output([binary], cwd=self.cwd, timeout=15)
        self.assertEqual(output, b'timerfd clocks ok\n')
        return binary, output

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = subprocess.run([KERNEL, backend, '--memory', '256', '--elf', '/probe',
                                    binary, '--', '/probe'], cwd=self.cwd, capture_output=True,
                                   stdin=subprocess.DEVNULL, timeout=45)
                self.assertEqual((p.returncode, p.stdout), (0, output), p.stderr)

    def test_repinned(self):
        cases = (
            ('timerCall', 'TFOpen', 'if a == 7 goto accepted', 'if a == 6 goto accepted',
             'eq id (lit 0x7) accepted', 'eq id (lit 0x6) accepted'),
            ('timerCall', 'TFOpen', 'r = call wallSeconds\nif r == 0',
             'r = call wallSeconds\nif r == 1', 'eq utc z invalid', 'eq utc (lit 0x1) invalid'),
            ('timerCreate', 'TFScan', 'proc timerCreate flags marker',
             'proc timerCreate marker flags', '(records flags marker : V)', '(records marker flags : V)'),
            ('timerCreate_scan', 'TFMark', 'store64 p marker', 'store64 p 1',
             'write64 slot z marker', 'write64 slot z (lit 0x1)'),
            ('timerClock', 'TFTime', 'ticks = call kTicks\nstart = start / 100',
             'ticks = call kTicks\nticks = call kTicks\nstart = start / 100',
             'tick (fun (ticks : V) => quot start',
             '(fun (k : V -> R) => tick (fun (ignored : V) => tick k)) (fun (ticks : V) => quot start'),
            ('timerClock', 'TFTime', 'sec = sec - start', 'sec = start - sec',
             'sat b a', 'sat a b'),
            ('timerClock', 'TFTime', 'ns = ticks % 100', 'ns = start % 100',
             'rem ticks rate', 'rem a rate'),
            ('timerClock', 'TFTime', 'sec = epoch + sec\nif sec > 9223372036',
             'sec = epoch + sec\nif sec > 9223372037',
             'lt (lit 0x225c17d04) sec (ret cap)', 'lt (lit 0x225c17d05) sec (ret cap)'),
            ('timerCall_lookup', 'TFArm', 'if flags > 3', 'if flags > 1',
             'lt (lit 0x3) flags invalid', 'lt one flags invalid'),
            ('timerCall_lookup', 'TFArm', 'flags = flags & 1', 'flags = flags & 3',
             'eq (band flags one) one', 'eq (band flags (lit 0x3)) one'),
            ('timerCall_lookup', 'TFArm', 'due = due + now', 'due = due + period',
             'relative := plus due now', 'relative := plus due period'),
            ('timerReady', 'TFReady', 'now = call timerClock p\nif due > now goto no',
             'now = call timerClock desc\nif due > now goto no',
             'clock slot (fun (now : V) => lt now due no', 'clock desc (fun (now : V) => lt now due no'),
            ('timerIO', 'TFRead', 'now = call timerClock p\nif due > now goto wait',
             'now = call timerClock desc\nif due > now goto wait',
             'clock slot (fun (now : V) => lt now due wait',
             'clock desc (fun (now : V) => lt now due wait'),
        )
        check_dispatch(self, HERE, FORM, [('Timer', 'Timer', *case) for case in cases])


if __name__ == '__main__':
    unittest.main()
