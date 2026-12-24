"""Clock origin, RTC second carry, and proof checks against coherent changes."""
from pathlib import Path
import subprocess
import unittest

import test_machine

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#include <sys/time.h>
#include <time.h>
#include <stdio.h>

static long ns(clockid_t which) {
    struct timespec t;
    if (clock_gettime(which, &t) || t.tv_sec < 0 || t.tv_nsec < 0 ||
        t.tv_nsec >= 1000000000) return -1;
    return t.tv_sec * 1000000000L + t.tv_nsec;
}

int main(void) {
    long first = ns(CLOCK_MONOTONIC);
    if (first < 1000 || ns(CLOCK_BOOTTIME) < 1000) return 1;
    long m = first, wall = ns(CLOCK_REALTIME);
    if (wall <= 0) return 2;
    // Span an entire second, not merely the top of one chosen tick.
    do {
        struct timespec wait = {0, 3000000};
        if (nanosleep(&wait, NULL)) return 3;
        long a = ns(CLOCK_MONOTONIC), b = ns(CLOCK_REALTIME);
        if (a < m || b < wall) return 4;
        m = a; wall = b;
    } while (m - first < 1050000000L);
    puts("clock origin ok");
}
'''


class ClockOrigin(unittest.TestCase):
    setUp = test_machine.FormApplications.setUp
    _valid_frame = test_machine.FormApplications._valid_frame
    _assert_repinned_rejected = test_machine.FormApplications._assert_repinned_rejected

    def test_linux_abi(self):
        probe = self.cwd / 'clock-origin'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', probe],
                       input=PROBE.encode(), check=True, timeout=30)
        expected = subprocess.check_output([probe], cwd=self.cwd, timeout=15)
        self.assertEqual(expected, b'clock origin ok\n')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                p = subprocess.run([KERNEL, backend, '--memory', '256', '--elf', '/probe',
                                    probe, '--', '/probe'], cwd=self.cwd, capture_output=True,
                                   stdin=subprocess.DEVNULL, timeout=30)
                self.assertEqual((p.returncode, p.stdout), (0, expected), p.stderr)

    def test_repinned(self):
        for unit, module, decl, before, after, plan, changed in (
            ('Supervisor', 'AdapterFlow', 'bootTimeChecked',
             'ticks = ticks + 1\nreturn ticks', 'ticks = ticks + 2\nreturn ticks',
             'ret (plus ticks (lit 0x1))', 'ret (plus ticks (lit 0x2))'),
            ('Wall', 'WallFlow', 'wallPhaseChecked',
             'ticks = ticks - start', 'ticks = start - ticks',
             'sat n s', 'sat s n'),
        ):
            with self.subTest(unit=unit):
                baseline = self._valid_frame(unit)
                for name, old, new in [(unit, before, after), (module, plan, changed)]:
                    path = self.cwd / (name + '.form')
                    text = path.read_text()
                    self.assertIn(old, text)
                    path.write_text(text.replace(old, new, 1))
                self._assert_repinned_rejected(baseline, decl.encode())


if __name__ == '__main__':
    unittest.main()
