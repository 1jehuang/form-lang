"""Process timer ABI and coordinated proof mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>
#define CHECK(ok) do { if (!(ok)) return __LINE__; } while (0)
#define ERROR(call,code) CHECK((call) == -1 && errno == (code))
#define GET(dst) syscall(SYS_timer_gettime,id,dst)
#define SET(mode,src,dst) syscall(SYS_timer_settime,id,mode,src,dst)
#define DEL(key) syscall(SYS_timer_delete,key)
static int empty(struct itimerspec t) {
    return !(t.it_interval.tv_sec || t.it_interval.tv_nsec ||
             t.it_value.tv_sec || t.it_value.tv_nsec);
}
int main(void) {
    struct sigevent ev = {.sigev_notify = SIGEV_NONE};
    int id = -1;
    ERROR(syscall(SYS_timer_create,999,&ev,&id),EINVAL);
    ERROR(syscall(SYS_timer_create,1,1L,&id),EFAULT);
    ERROR(syscall(SYS_timer_create,1,&ev,1L),EFAULT);
    for (int clk = 0; clk <= 1; ++clk) {
        struct itimerspec t = {{0,0},{0,1000000000}}, old;
        CHECK(!syscall(SYS_timer_create,clk,&ev,&id));
        ERROR(GET(1L),EFAULT);
        ERROR(SET(0,1L,NULL),EFAULT);
        ERROR(SET(0,&t,NULL),EINVAL);
        CHECK(!GET(&old) && empty(old));
        t.it_value = (struct timespec){60,0};
        t.it_interval = (struct timespec){3,123};
        ERROR(SET(0,&t,1L),EFAULT);
        CHECK(!GET(&old) && old.it_value.tv_sec > 0 && old.it_interval.tv_nsec == 123);
        t.it_value.tv_sec = 0;
        CHECK(!SET(0,&t,&old) && old.it_interval.tv_sec == 3);
        CHECK(!GET(&old) && empty(old));
        t.it_interval = (struct timespec){0,0};
        t.it_value.tv_nsec = 1;
        CHECK(!SET(TIMER_ABSTIME,&t,&old) && empty(old));
        CHECK(!GET(&old) && empty(old));
        t.it_interval.tv_sec = 1;
        CHECK(!SET(TIMER_ABSTIME,&t,NULL));
        CHECK(!GET(&old) && old.it_interval.tv_sec == 1 &&
              (old.it_value.tv_sec || old.it_value.tv_nsec));
        CHECK(!syscall(SYS_timer_getoverrun,id));
        CHECK(!DEL(id));
        ERROR(DEL(id),EINVAL);
        ERROR(GET(&old),EINVAL);
        int prev = id;
        for (int i = 0; i < 260; ++i) {
            CHECK(!syscall(SYS_timer_create,clk,&ev,&id));
            ERROR(DEL(prev),EINVAL);
            CHECK(!GET(&old) && empty(old));
            CHECK(!DEL(id));
            prev = id;
        }
    }
    puts("clockevent ok");
}
'''


class ClockEvent(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'clockevent'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=30)
        self.assertEqual(native, b'clockevent ok\n')
        return tmp, binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        tmp, binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/clockevent', binary, '--', '/clockevent'],
                                        cwd=tmp.name, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


class ClockEventProof(unittest.TestCase):
    def test_repinned_timers(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'ClockEvent', 'ClockEventFlow', 'ClockEventLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'ClockEvent.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for segment, before, after, spec, change in (
                ('ceNew', 'event 64 0', 'event 63 0', '', ''),
                ('ceNew_scan', 'i < 256', 'i < 257', '', ''),
                ('clockExit_scan', 'owner != pid', 'owner == pid', '', ''),
                ('ceSet', 'src 32 0', 'src 31 0', '', ''),
                ('clockEvent', 'b 32 1', 'b 32 0', '', ''),
                ('both', 'id & 255', 'id & 511', 'band id (lit 0xff)', 'band id (lit 0x1ff)'),
                ('both', 'if r != pid', 'if r != id', 'eq owner pid', 'eq owner id'),
                ('both', 'id & 0xffffff00', 'id & 0xffff0000', '0xffffff00', '0xffff0000'),
            ):
                with self.subTest(segment=segment, mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'ClockEvent.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'ClockEvent.form').write_text(source.replace(before, after))
                    plan = (HERE / 'ClockEventFlow.form').read_text()
                    declaration = 'ArchFlow_' + segment
                    if segment == 'both':
                        prefix, lookup = plan.split('def Plan_ceFind ')
                        self.assertEqual(lookup.count(spec), 1)
                        plan = prefix + 'def Plan_ceFind ' + lookup.replace(spec, change)
                        declaration = 'CEAdmitted'
                    (root / 'ClockEventFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module ClockEvent [0-9a-f]{64}$',
                                             b'module ClockEvent ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
