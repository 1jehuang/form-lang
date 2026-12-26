"""Linux KVM: paired option policy and two accounts of the same public job."""
from contextlib import ExitStack
import fcntl
import os
from pathlib import Path
import select
import signal
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'


class PairPolicy(unittest.TestCase):
    def check_cli(self, expected, *args):
        # No inherited paired endpoints. Accepted arguments should stop at
        # portInit before archive preparation or hardware access.
        p = subprocess.run([KERNEL, *args, '--', '/usr/bin/true'], close_fds=True,
                           stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
        self.assertEqual((p.returncode, p.stdout, p.stderr), expected)

    def test_ordinary_options_in_either_order(self):
        self.check_cli((126, b'', b''), '--pair')
        invalid = (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
        with tempfile.TemporaryDirectory() as volume:
            # A pair takes two volumes, so the option itself is valid. Without
            # endpoints it stops at portInit, before volumes are counted.
            # PairStreams checks that one volume is refused with endpoints.
            option = '--volume', Path(volume).resolve()
            for args in [('--pair', *option), (*option, '--pair')]:
                with self.subTest(args=args):
                    self.check_cli((126, b'', b''), *args)
            for option in [('--tasks', '64'), ('--tasks', '2'),
                           ('--cpus', '1'), ('--cpus', '2'),
                           ('--root',),
                           ('--initramfs', '/public.cpio'),
                           ('--allow-tcp', '127.0.0.2:8080'),
                           ('--report',), ('--trace',), ('--stdin',)]:
                for args in [('--pair', *option), (*option, '--pair')]:
                    with self.subTest(args=args):
                        self.check_cli(invalid, *args)


class PairStreams(unittest.TestCase):
    def run_pair(self, left, right, before=(), after=()):
        # Never inherit an interactive console. Only the child's ends are
        # nonblocking, and every dup source is above every destination.
        cmd = 'read -r id; printf "out:%s\n" "$id"; printf "err:%s\n" "$id" >&2; test "$id" != fail'
        argv = [str(KERNEL), *before, '--pair', *after, '--memory', '256', '--wall-ms', '15000',
                '--', '/bin/sh', '-ec', cmd]
        outputs = {}
        with ExitStack() as parent:
            actions = []
            with ExitStack() as child:
                for fd in range(7):
                    read, write = os.pipe()
                    src, other = (read, write) if fd in (0, 3) else (write, read)
                    # Close the input writer after spawn, before waiting.
                    (child if fd in (0, 3) else parent).callback(os.close, other)
                    try:
                        os.set_blocking(src, False)
                        high = fcntl.fcntl(src, fcntl.F_DUPFD_CLOEXEC, 10)
                    finally:
                        os.close(src)
                    child.callback(os.close, high)
                    actions.append((os.POSIX_SPAWN_DUP2, high, fd))
                    if fd in (0, 3):
                        value = (left if fd == 0 else right) + b'\n'
                        self.assertEqual(os.write(other, value), len(value))
                    else:
                        outputs[fd] = other
                pid = os.posix_spawn(KERNEL, argv, {}, file_actions=actions)

            # Replies are smaller than a pipe. Wait for exit before reading;
            # a leaked writer must fail the EOF check, not hang the test.
            ready = os.pidfd_open(pid)
            parent.callback(os.close, ready)
            if not select.select([ready], [], [], 25)[0]:
                os.kill(pid, signal.SIGKILL)
                os.waitpid(pid, 0)
                self.fail('pair did not retire both accounts')
            _, status = os.waitpid(pid, 0)
            streams = {}
            for fd, peer in outputs.items():
                os.set_blocking(peer, False)
                streams[fd] = os.read(peer, 4096)
                self.assertEqual(os.read(peer, 1), b'')
            return os.waitstatus_to_exitcode(status), streams

    def test_separate_streams_and_exits(self):
        for a, b, mask in [(b'alpha', b'beta', 0), (b'fail', b'beta', 1), (b'alpha', b'fail', 2)]:
            with self.subTest(left=a, right=b):
                self.assertEqual(self.run_pair(a, b), (mask, {
                    1: b'out:' + a + b'\n', 5: b'err:' + a + b'\n', 2: b'',
                    4: b'out:' + b + b'\n', 6: b'err:' + b + b'\n'}))

    def test_one_volume_is_refused_before_boot(self):
        refused = (1, {1: b'', 2: b'form-kernel: invalid arguments or bindings (see --help)\n',
                       4: b'', 5: b'', 6: b''})
        with tempfile.TemporaryDirectory() as volume:
            option = '--volume', str(Path(volume).resolve())
            for order in [{'before': option}, {'after': option}]:
                with self.subTest(**order):
                    self.assertEqual(self.run_pair(b'alpha', b'beta', **order), refused)
                    self.assertEqual(os.listdir(volume), [])


if __name__ == '__main__':
    unittest.main()
