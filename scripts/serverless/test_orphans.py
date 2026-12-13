"""Linux crash tests with the real ingress CLI, checker and QEMU (paired.elf built)."""
import ctypes
import json
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import time
import unittest

from ingress import init, invoke
from paired import bounded

INGRESS = Path(__file__).resolve().with_name('ingress.py')
CALL = {'epoch': 0, 'input': 41, 'program': '01'}
NEXT = CALL | {'epoch': 1}


def children(pid):
    return list(map(int, Path(f'/proc/{pid}/task/{pid}/children').read_text().split()))


def stopped(pid):
    return Path(f'/proc/{pid}/stat').read_text().rsplit(')', 1)[1].startswith(' T')


class Orphans(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.account = self.root / 'private.db'
        init(self.account, 2)
        # Adopt orphan guardians ourselves, even under a non-reaping PID 1.
        prctl = ctypes.CDLL(None).prctl
        old = ctypes.c_int()
        self.assertEqual(prctl(37, ctypes.byref(old), 0, 0, 0), 0)
        self.assertEqual(prctl(36, 1, 0, 0, 0), 0)
        self.addCleanup(prctl, 36, old.value, 0, 0, 0)

    def freeze_stage(self, host, vm):
        # Stop the actual executable, not a wrapper or a mocked boot. For
        # check.py wait for its subprocess too, to exercise tree cleanup.
        end = time.monotonic() + 15
        while time.monotonic() < end and host.poll() is None:
            time.sleep(.002)
            try:
                for guard in children(host.pid):
                    for pid in children(guard):
                        cmd = Path(f'/proc/{pid}/cmdline').read_bytes().split(b'\0')
                        if vm:
                            if Path(os.fsdecode(cmd[0])).name != 'qemu-system-x86_64':
                                continue
                        elif b'scripts/kpages/check.py' not in cmd or not children(pid):
                            continue
                        os.kill(pid, signal.SIGSTOP)
                        os.kill(guard, signal.SIGSTOP)
                        while time.monotonic() < end:
                            if stopped(pid) and stopped(guard):
                                return guard, pid, children(pid)
                            time.sleep(.002)
                        self.fail('failed to stop processes')
            except (FileNotFoundError, ProcessLookupError):
                continue  # checker-to-QEMU handoff
        self.fail('did not observe live stage')

    def crash(self, vm):
        host = subprocess.Popen([sys.executable, INGRESS, self.account], stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, env=os.environ | {'TMPDIR': str(self.root)})
        guard = None

        def cleanup():
            pending = children(host.pid) if host.poll() is None else [guard]
            host.kill()
            host.wait(5)
            host.stdin.close()
            host.stdout.close()
            # Resume any guardian left stopped by a failed assertion.
            for pid in pending:
                if pid in children(os.getpid()):
                    os.kill(pid, signal.SIGCONT)
                    os.waitpid(pid, 0)
        self.addCleanup(cleanup)
        host.stdin.write(json.dumps(CALL).encode() + b'\n')
        host.stdin.flush()
        guard, leader, helpers = self.freeze_stage(host, vm)
        if not vm:
            self.assertTrue(helpers)
        fd = os.pidfd_open(guard)
        self.addCleanup(os.close, fd)
        poll = select.poll()
        poll.register(fd, select.POLLIN)
        host.kill()
        self.assertEqual(host.wait(5), -signal.SIGKILL)
        # Artificially widen the post-crash window. Even cancellation must
        # fail closed until the surviving guardian has drained its children.
        self.assertTrue(stopped(leader))
        self.assertEqual(invoke(self.account, NEXT), {'status': 'rejected'})
        self.assertEqual(invoke(self.account, {'epoch': 1, 'cancel': True}), {'status': 'rejected'})
        os.kill(guard, signal.SIGCONT)
        self.assertTrue(poll.poll(3000), 'guardian waited for normal timeout')
        self.assertEqual(os.waitpid(guard, 0), (guard, 0))
        for pid in [guard, leader, *helpers]:
            self.assertFalse(Path(f'/proc/{pid}').exists(), f'survivor or zombie: {pid}')
        guard = None
        self.assertEqual(list(self.root.rglob('*.elf')), [])
        out = subprocess.check_output([sys.executable, INGRESS, self.account], timeout=45,
                                      input=''.join(json.dumps(r)+'\n' for r in (CALL, NEXT)), text=True)
        self.assertEqual(list(map(json.loads, out.splitlines())),
                         [{'status': 'rejected'}, {'status': 'result', 'value': 42}])

    def test_checker_sigkill(self):
        self.crash(False)

    def test_qemu_sigkill(self):
        self.crash(True)

    def test_detached_child(self):
        for timeout in (False, True):
            with self.subTest(timeout=timeout):
                marker = self.root / str(timeout)
                code = ('import subprocess,sys,time,pathlib; '
                        'p=subprocess.Popen([sys.executable,"-c","import time;time.sleep(30)"],'
                        'start_new_session=True); pathlib.Path(sys.argv[1]).write_text(str(p.pid)); '
                        f'time.sleep({30 if timeout else 0})')
                argv = [sys.executable, '-c', code, marker]
                if timeout:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        bounded(argv, 1, self.root)
                else:
                    self.assertEqual(bounded(argv, 5, self.root), (0, b''))
                self.assertFalse(Path('/proc', marker.read_text()).exists())


if __name__ == '__main__':
    unittest.main()
