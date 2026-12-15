"""Resident durability and lifecycle tests. Use only disposable accounts.

Run with python3 -B scripts/kernel/test_service.py after build.sh. SIGKILL
models loss of this service process, not host power or guardian failure.
"""
from contextlib import closing, redirect_stdout
import ctypes
import fcntl
import io
import json
import os
from pathlib import Path
import select
import signal
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

import machine
import service
from anchor import Anchor
from ingress import BURST, _state, init, invoke

CALL = {'epoch': 0, 'input': 41, 'program': '01'}
RESULT = {'status': 'result', 'value': 42}
CANCEL = {'epoch': 0, 'cancel': True}
REJECT = {'status': 'rejected'}
CANCELLED = {'status': 'cancelled'}


class Accounts(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        anchors = self.base / 'anchors'
        anchors.mkdir(mode=0o700)
        env = patch.dict(os.environ, FORM_ANCHOR_ROOT=str(anchors))
        env.start()
        self.addCleanup(env.stop)

    def create(self, n, fuel=8):
        paths = [self.base / f'{i}.db' for i in range(n)]
        for path in paths:
            init(path, fuel)
        return paths

    def settled(self, path, epoch, fuel):
        anchor = Anchor(path)
        with closing(sqlite3.connect(path.as_uri() + '?mode=rw', uri=True)) as db:
            state = _state(db)
        self.assertEqual(state[1:3], (str(epoch), str(fuel)))
        # No recovery call here: both digests must already be settled.
        self.assertEqual(anchor.record.read_bytes()[:64], 2 * anchor.digest(state))

    def test_sixteen_owners_reuse_and_restart(self):
        paths = self.create(16, 259)
        owners = range(16)
        full = {i: CALL | {'input': 250 + i if i < 6 else i, 'program': '00'*255+'01'}
                for i in reversed(owners)}
        # Check *all* settled account pairs before the first VM submission.
        with service.Session(paths) as session:
            batch = session.vm.batch

            def paid(packets):
                for path in paths:
                    self.settled(path, 1, 3)
                return batch(packets)

            with patch.object(session.vm, 'batch', paid):
                self.assertEqual(session.submit(full), {
                    i: RESULT | {'value': (req['input'] + 1) % 256} for i, req in full.items()})
            self.assertEqual(session.submit(full), {i: REJECT for i in owners})
            self.assertEqual(session.vm.count, 16)
            # Move the ready cursor, then request both sides of the wrap.
            self.assertEqual(session.submit({7: CANCEL | {'epoch': 1}}), {7: CANCELLED})
            time.sleep(.05)
            self.assertEqual(session.submit({i: CALL | {'epoch': 1, 'program': 'ff01'}
                                             for i in owners}),
                             {i: REJECT if i == 7 else {'status': 'invalid'} for i in owners})
            self.assertEqual(session.submit({i: CALL | {'epoch': 2} for i in owners}),
                             {i: RESULT for i in owners})
            self.assertEqual(session.vm.count, 48)
            for i, path in enumerate(paths):
                self.settled(path, 3, 2 if i == 7 else 0)
        with service.Session(paths[::-1]) as restart:
            # Reassign every physical slot. The path, not last boot's slot,
            # determines the surviving epoch, bucket and balance.
            self.assertEqual(restart.submit({i: CALL | {'epoch': 2} for i in owners}),
                             {i: REJECT for i in owners})
            self.assertEqual(restart.submit({i: CALL | {'epoch': 3} for i in owners}),
                             {i: RESULT if i == 8 else REJECT for i in owners})
            self.assertEqual(restart.vm.count, 1)
        self.settled(paths[7], 4, 1)

    def test_structured_batch(self):
        paths = self.create(2, 255)
        bits = {'epoch': 0, 'bitset': '1' * 255}
        distance = {'epoch': 0, 'hamming': ['00' * 31, 'ff' * 31]}
        batches = [
            [bits | {'bitset': '1' * 256}, distance | {'hamming': ['00', '']}],
            [bits | {'bitset': '1012'}, distance | {'hamming': ['ff' * 32, '00' * 32]}],
            [bits | {'owner': 0}, distance],
            [bits, distance],
            [{'epoch': 1, 'bitset': '0'}, {'epoch': 1, 'hamming': ['AA', 'aa']}],
            [{'epoch': 1, 'hamming': ['', '']}, {'epoch': 1, 'bitset': '1010010'}],
        ]
        # Use the CLI parser in-process so --kvm exercises the same real service.
        data = b''.join(json.dumps(row).encode('ascii') + b'\n' for row in batches)
        out = io.StringIO()
        with redirect_stdout(out):
            service.run(paths, io.BytesIO(data))
        self.assertEqual([json.loads(row) for row in out.getvalue().splitlines()], [
            [REJECT, REJECT], [REJECT, REJECT],
            [REJECT, RESULT | {'value': 248}], [RESULT | {'value': 255}, REJECT],
            [REJECT, REJECT], [RESULT | {'value': 0}, RESULT | {'value': 3}],
        ])
        for path in paths:
            self.settled(path, 2, 0)

    def test_account_boundaries_and_locks(self):
        a, b = self.create(2)
        for paths in ([], [a]*17):
            with self.assertRaises(ValueError):
                service.Session(paths)
        with self.assertRaises(BlockingIOError), service.Session([a, a]):
            self.fail('duplicate account')
        with service.Session([a]) as session:
            with self.assertRaises(BlockingIOError), service.Session([b, a]):
                self.fail('overlapping service')
            self.assertEqual(invoke(a, CANCEL), REJECT)
            self.assertEqual(invoke(b, CANCEL), CANCELLED)  # Partial entry released b.
            for bad in ({}, {False: CALL}, {1: CALL}, {-1: CALL}, [CALL]):
                with self.assertRaises(ValueError):
                    session.submit(bad)
            for bad in (None, [], CALL | {'epoch': False}, CALL | {'epoch': machine.MAX},
                        CALL | {'input': True}, CALL | {'input': 256}, CALL | {'owner': 0},
                        CALL | {'program': 'a'}, CALL | {'program': '00'*257},
                        CALL | {'program': '  '}, CANCEL | {'cancel': 1}):
                self.assertEqual(session.submit({0: bad}), {0: REJECT})
            self.assertEqual(session.vm.count, 0)
            self.settled(a, 0, 8)
            self.assertEqual(session.submit({0: CALL}), {0: RESULT})
        with self.assertRaises(RuntimeError):
            session.submit({0: CALL})
        self.assertEqual(invoke(a, CANCEL | {'epoch': 1}), CANCELLED)

    def test_bucket_survives_reboot(self):
        paths = self.create(1, 0)
        with patch('ingress.time.time_ns', return_value=123):
            with service.Session(paths) as session:
                for i in range(BURST):
                    self.assertEqual(session.submit({0: CANCEL | {'epoch': i}}), {0: CANCELLED})
            with service.Session(paths) as session:
                call = {0: CALL | {'epoch': BURST, 'program': ''}}
                self.assertEqual(session.submit(call), {0: REJECT})
                with patch('ingress.time.time_ns', return_value=0):
                    self.assertEqual(session.submit(call), {0: REJECT})
                with patch('ingress.time.time_ns', return_value=10**9 + 123):
                    self.assertEqual(session.submit(call), {0: RESULT | {'value': 41}})
        self.settled(paths[0], BURST + 1, 0)

    def test_rollback_refused_before_boot(self):
        a, b = self.create(2)
        old = b.read_bytes()
        with service.Session([a, b]) as session:
            self.assertEqual(session.submit({1: CALL}), {1: RESULT})
        current = b.read_bytes()
        b.write_bytes(old)
        with patch.object(machine, 'boot') as start:
            with self.assertRaisesRegex(ValueError, 'rollback'), service.Session([a, b]):
                self.fail('stale snapshot')
            start.assert_not_called()
        b.write_bytes(current)
        with service.Session([a, b]) as session:
            self.assertEqual(session.submit({1: CALL, 0: CALL}), {1: REJECT, 0: RESULT})

    def interrupted_payment(self, after_commit):
        a, b, c = self.create(3)
        second = Anchor(b).key
        publish = Anchor.publish

        def cut(anchor, old, new):
            if second == anchor.key and old == new and after_commit:
                raise OSError('lost after commit')
            publish(anchor, old, new)
            if second == anchor.key and not after_commit:
                raise OSError('lost before commit')

        with self.assertRaisesRegex(RuntimeError, 'incomplete resident transaction'):
            with service.Session([a, b, c]) as session:
                with patch.object(Anchor, 'publish', cut), patch.object(session.vm, 'batch') as submit:
                    with self.assertRaisesRegex(OSError, 'lost'):
                        session.submit({0: CALL, 1: CALL, 2: CALL})
                    submit.assert_not_called()
                # Even a caller catching the exception cannot restart this VM.
                with self.assertRaises(RuntimeError):
                    session.submit({2: CALL})
        self.settled(a, 1, 7)
        self.settled(c, 0, 8)
        with service.Session([a, b, c]) as session:
            self.settled(b, int(after_commit), 8 - int(after_commit))
            self.assertEqual(session.submit({0: CALL, 1: CALL, 2: CALL}),
                             {0: REJECT, 1: REJECT if after_commit else RESULT, 2: RESULT})
        for path in (a, b, c):
            self.settled(path, 1, 7)

    def test_interrupted_before_commit(self):
        self.interrupted_payment(False)

    def test_interrupted_after_commit(self):
        self.interrupted_payment(True)

    def test_disagreement_before_ack(self):
        paths = self.create(2)
        with self.assertRaisesRegex(RuntimeError, 'Lean prediction'):
            with service.Session(paths) as session:
                predict = session.vm._predict

                def different(*args):
                    reply = bytearray(predict(*args))
                    reply[18] ^= 1
                    return reply

                with patch.object(session.vm, '_predict', different), patch.object(
                        session.vm, '_send', wraps=session.vm._send) as tx:
                    try:
                        session.submit({0: CALL, 1: CALL})
                    finally:
                        self.assertEqual(tx.call_count, 1)  # batch only, no ACK
        with service.Session(paths) as restart:
            self.assertEqual(restart.submit({0: CALL, 1: CALL}), {0: REJECT, 1: REJECT})
            self.assertEqual(restart.submit({0: CALL | {'epoch': 1}, 1: CANCEL | {'epoch': 1}}),
                             {0: RESULT, 1: CANCELLED})

    def test_process_loss_before_ack(self):
        paths = self.create(2)
        # Adopt the service's guardian and predictor, even under a non-reaping
        # PID 1. Only test-owned children are signalled or waited for.
        prctl = ctypes.CDLL(None).prctl
        old = ctypes.c_int()
        self.assertEqual(prctl(37, ctypes.byref(old), 0, 0, 0), 0)
        self.assertEqual(prctl(36, 1, 0, 0, 0), 0)
        self.addCleanup(prctl, 36, old.value, 0, 0, 0)
        script = '''
import os, signal, sys, service, machine
with service.Session(sys.argv[1:]) as session:
    checked = session.vm._match
    def hold(expected, end):
        data = checked(expected, end)
        if len(data) == machine.RECORD.size:
            print('first reply checked', flush=True)
            signal.pause()
        return data
    session.vm._match = hold
    session.submit({0: dict(epoch=0,input=41,program='01'), 1: dict(epoch=0,cancel=True)})
'''
        def children(pid):
            return list(map(int, Path(f'/proc/{pid}/task/{pid}/children').read_text().split()))

        before = set(children(os.getpid()))
        with subprocess.Popen([sys.executable, '-B', '-c', script, *paths], cwd=Path(__file__).parent,
                              stdout=subprocess.PIPE) as host:
            guardian = None
            try:
                self.assertTrue(select.select([host.stdout], [], [], 25)[0])
                self.assertEqual(host.stdout.readline(), b'first reply checked\n')
                owned = children(host.pid)
                self.assertEqual(len(owned), 2)
                guardian, = [pid for pid in owned if children(pid)]
                vm, = children(guardian)
                # Widen the normally short interval before the guardian reaps
                # the VM. Neither lane may be reopened during that interval.
                os.kill(guardian, signal.SIGSTOP)
                deadline = time.monotonic() + 5
                while not Path(f'/proc/{guardian}/stat').read_text().rsplit(')', 1)[1].startswith(' T'):
                    self.assertLess(time.monotonic(), deadline)
                    time.sleep(.002)
                host.kill()
                self.assertEqual(host.wait(5), -signal.SIGKILL)
                for path in paths:
                    self.assertEqual(invoke(path, CANCEL | {'epoch': 1}), REJECT)
                    with Anchor(path).lock.open('rb') as lock, self.assertRaises(BlockingIOError):
                        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                self.assertTrue(Path(f'/proc/{vm}').is_dir())
            finally:
                if host.poll() is None:
                    host.kill()
                    host.wait(5)
                adopted = set(children(os.getpid())) - before
                if guardian in adopted:
                    os.kill(guardian, signal.SIGCONT)
                for pid in adopted:
                    with closing(os.fdopen(os.pidfd_open(pid), 'rb', buffering=0)) as fd:
                        self.assertTrue(select.select([fd], [], [], 10)[0], 'child not drained')
                    _, code = os.waitpid(pid, 0)
                    if pid == guardian:
                        self.assertEqual(code, 0)
        self.assertEqual(set(owned), adopted)
        self.assertFalse(Path(f'/proc/{vm}').exists())
        self.settled(paths[0], 1, 7)
        self.settled(paths[1], 1, 8)
        with service.Session(paths) as restart:
            self.assertEqual(restart.submit({0: CALL, 1: CANCEL}), {0: REJECT, 1: REJECT})
            self.assertEqual(restart.submit({0: CALL | {'epoch': 1}, 1: CALL | {'epoch': 1}}),
                             {0: RESULT, 1: RESULT})


if __name__ == '__main__':
    unittest.main()
