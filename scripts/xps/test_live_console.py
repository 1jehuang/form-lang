"""Inert resident frame and child ownership controls."""
import os
from pathlib import Path
from struct import pack
import unittest
from unittest.mock import patch

if __package__:
    from . import live_console as live
else:
    import live_console as live


def record(tag, data):
    return pack('<BH', tag, len(data)) + data


CMD = ['fake', '-nic', 'none', '-serial', 'file:serial', '-debugcon', 'file:wire']
LOG = b'Form Kernel: x86_64\n'
HEAD = record(3, LOG)
SERVICE = b'FORM PID1 TARGET 42\n'
DONE = b'FORM CONTROL DONE\n'
GOOD = HEAD + record(1, SERVICE + DONE)


class Resident(unittest.TestCase):
    def capture(self, chunks, exited=False, stuck=False, message=None, status=0):
        cmd = CMD.copy()
        with (patch.object(live.subprocess, 'Popen') as spawn,
              patch.object(live.selectors, 'DefaultSelector') as selector,
              patch.object(live.os, 'read', side_effect=chunks)):
            child = spawn.return_value.__enter__.return_value
            child.poll.return_value = 0 if exited else None
            child.wait.return_value = status
            if message is None:
                message = b'qemu-system-x86_64: terminating on signal 15 from pid %d (python3)\n' % os.getpid()
            def stop():
                spawn.call_args.kwargs['stderr'].write(message)
            child.terminate.side_effect = stop
            if stuck:
                child.wait.side_effect = [live.subprocess.TimeoutExpired('fake', 2), 0]
            selector.return_value.__enter__.return_value.select.side_effect = [True]*len(chunks) + [False]
            try:
                return live.collect(Path('.'), cmd, 10)
            finally:
                self.assertEqual(cmd, CMD)
                self.assertEqual(spawn.call_args.args[0], CMD[:-1] + ['stdio'])
                self.assertEqual(child.terminate.call_count, int(not exited))
                self.assertEqual(child.kill.call_count, int(stuck))
                self.assertEqual(child.wait.call_count, 1 + int(stuck))

    def test_split(self):
        self.assertEqual(self.capture([GOOD]), (SERVICE + DONE, b'', LOG))
        data = SERVICE + DONE[:-1] + b'\r\n'
        wire = HEAD + b''.join(record(2, bytes([c])) for c in data)
        self.assertEqual(self.capture([bytes([c]) for c in wire]), (b'', data, LOG))

    def test_reject(self):
        for wire in (GOOD[:-1], GOOD[len(HEAD):], HEAD + record(1, DONE),
                     HEAD + record(1, SERVICE + DONE + DONE), GOOD + b'\x01',
                     HEAD + record(1, SERVICE + b'x' + DONE), HEAD + record(3, SERVICE + DONE),
                     HEAD + record(4, b'\x00'), HEAD + record(5, DONE), record(1, b''),
                     record(1, bytes(16385)), HEAD + record(3, b'tick limit') + GOOD,
                     HEAD + record(3, b'Fault') + GOOD, GOOD + record(2, DONE)):
            with self.subTest(size=len(wire)), self.assertRaises(ValueError):
                self.capture([wire, b''])
        for chunks in ([GOOD, b''], [GOOD, GOOD], [GOOD, record(4, b'\0')]):
            with self.assertRaises(ValueError):
                self.capture(chunks)
        with self.assertRaises(ValueError):
            self.capture([GOOD], exited=True)
        with self.assertRaises(TimeoutError):
            self.capture([GOOD[:-1]])
        with self.assertRaisesRegex(ValueError, 'oversized'):
            self.capture([record(3, bytes(16384))]*256)

    def test_termination(self):
        with self.assertRaisesRegex(RuntimeError, 'stop cleanly'):
            self.capture([GOOD], stuck=True)
        with self.assertRaises(RuntimeError):
            self.capture([GOOD], status=1)
        for message in (b'', b'warning\n',
                        b'qemu-system-x86_64: terminating on signal 15 from pid 0 (other)\n'):
            with self.assertRaises(RuntimeError):
                self.capture([GOOD], message=message)

    def test_command(self):
        with patch.object(live.subprocess, 'Popen') as spawn:
            for cmd in (CMD[:-1], CMD + CMD[-2:], CMD + ['-netdev', 'user'], CMD[3:]):
                with self.assertRaises(ValueError):
                    live.collect(Path('.'), cmd, 1)
            spawn.assert_not_called()


if __name__ == '__main__':
    unittest.main()
