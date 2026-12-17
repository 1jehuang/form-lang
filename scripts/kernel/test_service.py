"""Resident durability and lifecycle tests. Use only disposable accounts.

Run with python3 -B scripts/kernel/test_service.py after build.sh. SIGKILL
models loss of this service process, not host power or guardian failure.
"""
from contextlib import closing, contextmanager, redirect_stdout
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

    @patch('ingress.time.time_ns', return_value=123)
    def test_interrupted_rotated_restart(self, _clock):
        a, b, c = self.create(3)
        second = Anchor(b)
        publish = Anchor.publish

        def cut(anchor, old, new):
            if anchor.key == second.key and old == new:
                raise OSError('lost after second commit')
            publish(anchor, old, new)

        with self.assertRaisesRegex(RuntimeError, 'incomplete resident transaction'):
            with service.Session([a, b, c]) as session:
                with patch.object(session.vm, 'batch') as send:
                    with patch.object(Anchor, 'publish', cut), self.assertRaisesRegex(
                            OSError, 'lost after second commit'):
                        session.submit({0: CALL | {'program': '0001'},
                                        1: CALL | {'program': '000001'}, 2: CALL})
                    self.assertFalse(session.live)
                    with self.assertRaisesRegex(RuntimeError, 'not active'):
                        session.submit({2: CALL})
                    send.assert_not_called()
                    self.assertEqual(session.vm.count, 0)
        self.settled(a, 1, 6)
        self.settled(c, 0, 8)
        with closing(sqlite3.connect(b.as_uri() + '?mode=ro', uri=True)) as db:
            state = _state(db)
        self.assertEqual(state[1:3], ('1', '5'))
        pair = second.record.read_bytes()[:64]
        self.assertNotEqual(pair[:32], pair[32:])
        self.assertEqual(pair[32:], second.digest(state))

        paths = [c, a, b]
        owners = range(3)
        with service.Session(paths) as restart:
            self.settled(b, 1, 5)
            # Only c can execute a changed epoch-zero payload in its new slot.
            changed = {i: CALL | {'input': 10 + i} for i in owners}
            self.assertEqual(restart.submit(changed),
                             {0: RESULT | {'value': 11}, 1: REJECT, 2: REJECT})
            self.assertEqual(restart.vm.count, 1)
            ceilings = [7, 6, 5]
            for path, fuel in zip(paths, ceilings):
                self.settled(path, 1, fuel)
            for extra, reply in [(1, REJECT), (0, RESULT)]:
                calls = {i: CALL | {'epoch': 1, 'program': '00' * (fuel + extra - 1) + '01'}
                         for i, fuel in enumerate(ceilings)}
                self.assertEqual(restart.submit(calls), {i: reply for i in owners})

            # Silent debits cost one token each, just like c's visible call.
            # Cancel needs no fuel, so only the frozen bucket can stop it.
            for epoch in range(2, BURST + 1):
                reply = CANCELLED if epoch < BURST else REJECT
                self.assertEqual(restart.submit({i: CANCEL | {'epoch': epoch} for i in owners}),
                                 {i: reply for i in owners})
            self.assertEqual(restart.vm.count, 3 * BURST - 2)
        for path in paths:
            self.settled(path, BURST, 0)

    @contextmanager
    def refused_before_send(self, paths):
        with self.assertRaisesRegex(RuntimeError, 'incomplete resident transaction'):
            with service.Session(paths) as session:
                with patch.object(session.vm, '_send', wraps=session.vm._send) as tx:
                    yield session
                    tx.assert_not_called()
                    self.assertFalse(session.live)
                    self.assertFalse(session.vm.ready)
                    self.assertEqual(session.vm.count, 0)
                    # Retry after removing the fault, before closing this VM.
                    with self.assertRaisesRegex(RuntimeError, 'not active'):
                        session.submit({0: CALL})
                    tx.assert_not_called()

    def test_unpaid_grant_before_send(self):
        paths = self.create(1)
        with self.refused_before_send(paths) as session:
            with patch.object(service, '_reserve', return_value=True) as reserve:
                with self.assertRaises(RuntimeError):
                    session.submit({0: CALL})
                reserve.assert_called_once()
        self.settled(paths[0], 0, 8)

    def test_unpaid_second_grant_before_send(self):
        a, b = self.create(2)
        reserve = service._reserve

        def skip_second(path, anchor, epoch, cost):
            if path == b:
                self.settled(a, 1, 7)
                return True
            return reserve(path, anchor, epoch, cost)

        with self.refused_before_send([a, b]) as session:
            with patch.object(service, '_reserve', side_effect=skip_second) as calls:
                with self.assertRaises(RuntimeError):
                    session.submit({0: CALL, 1: CALL})
                self.assertEqual(calls.call_count, 2)
        self.settled(a, 1, 7)
        self.settled(b, 0, 8)

    def test_equal_cost_substitution_before_send(self):
        paths = self.create(1)
        with self.refused_before_send(paths) as session:
            batch = session.vm.batch

            def substitute(packets):
                altered = bytearray(packets[0])
                altered[9] ^= 1  # Input only, same epoch, program and cost.
                return batch({0: bytes(altered)})

            with patch.object(session.vm, 'batch', side_effect=substitute) as attempted:
                with self.assertRaises(RuntimeError):
                    session.submit({0: CALL})
                attempted.assert_called_once()
        self.settled(paths[0], 1, 7)

    def corrupted_account_before_send(self, offset):
        paths = self.create(1)
        with self.refused_before_send(paths) as session:
            predict = session.vm._predict

            def different(data, n, end):
                reply = bytearray(predict(data, n, end))
                reply[offset] ^= 1
                return bytes(reply)

            with patch.object(session.vm, '_predict', side_effect=different) as attempted:
                with self.assertRaises(RuntimeError):
                    session.submit({0: CALL})
                attempted.assert_called_once()
        self.settled(paths[0], 1, 7)

    def test_predicted_epoch_before_send(self):
        self.corrupted_account_before_send(19)

    def test_predicted_balance_before_send(self):
        self.corrupted_account_before_send(27)

    def test_predicted_next_before_send(self):
        self.corrupted_account_before_send(machine.RECORD.size + 4)

    def test_predicted_owner_before_send(self):
        self.corrupted_account_before_send(16)

    def test_unsettled_grant_before_send(self):
        path, = self.create(1)
        target = Anchor(path)
        initial = target.record.read_bytes()[:32]
        publish = Anchor.publish
        skipped = []

        def omit_settlement(anchor, old, new):
            if anchor.key == target.key and old == new:
                skipped.append(new)
                return
            publish(anchor, old, new)

        with self.refused_before_send([path]) as session:
            with patch.object(Anchor, 'publish', omit_settlement):
                with self.assertRaises(RuntimeError):
                    session.submit({0: CALL})
            self.assertEqual(len(skipped), 1)
        with closing(sqlite3.connect(path.as_uri() + '?mode=rw', uri=True)) as db:
            state = _state(db)
        self.assertEqual(state[1:3], ('1', '7'))
        self.assertEqual(skipped[0], target.digest(state))
        self.assertEqual(target.record.read_bytes()[:64], initial + skipped[0])

    def test_resettled_wrong_credit_before_send(self):
        path, = self.create(1)
        anchor = Anchor(path)
        # Start below capacity so the extra unit stays within the legal
        # range. Only the transition check can catch this discrepancy.
        with patch('ingress.time.time_ns', return_value=123):
            self.assertEqual(invoke(path, CANCEL), CANCELLED)
        with self.refused_before_send([path]) as session:
            batch = session.vm.batch

            def extra_credit(packets):
                # Keep the account and digest consistent, but refund one rate unit.
                with closing(sqlite3.connect(path.as_uri() + '?mode=rw', uri=True)) as db, db:
                    db.execute('UPDATE rate SET credit=credit+1 WHERE id=1')
                    digest = anchor.digest(_state(db))
                anchor.publish(digest, digest)
                return batch(packets)

            with patch.object(session.vm, 'batch', side_effect=extra_credit) as attempted, \
                    patch('ingress.time.time_ns', return_value=122):
                with self.assertRaisesRegex(RuntimeError, 'incorrect settled rate'):
                    session.submit({0: CALL | {'epoch': 1}})
                attempted.assert_called_once()
        self.settled(path, 2, 7)

    def test_corrupt_review_credit_before_send(self):
        path, = self.create(1)
        with self.refused_before_send([path]) as session:
            review = session.vm._review

            def corrupt(data, replies):
                approved, settled = review(data, replies)
                epoch, fuel, (updated, credit) = settled[0]
                # The first payment leaves maximum legal credit. Stay in range.
                self.assertGreater(credit, 0)
                settled[0] = (epoch, fuel, (updated, credit - 1))
                return approved, settled

            with patch.object(session.vm, '_review', side_effect=corrupt) as attempted:
                with self.assertRaisesRegex(RuntimeError, 'incomplete resident exchange'):
                    session.submit({0: CALL})
                attempted.assert_called_once()
        self.settled(path, 1, 7)

    def test_flipped_verdict_before_send(self):
        path, = self.create(1)
        with self.refused_before_send([path]) as session:
            receive = machine._receive
            verdicts = []

            def flip(stream, n, end):
                raw = receive(stream, n, end)
                if stream is session.vm.model and n == 1:
                    verdicts.append(raw)
                    return bytes([raw[0] ^ 1])
                return raw

            with patch.object(machine, '_receive', flip):
                with self.assertRaisesRegex(RuntimeError, 'resident settlement verdict disagrees'):
                    session.submit({0: CALL})
            self.assertEqual(verdicts, [b'\x01'])
        self.settled(path, 1, 7)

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

    @patch('ingress.time.time_ns', return_value=123)
    def test_approved_restart_replay(self, _clock):
        a, b = self.create(2, fuel=8)
        first, second = self.base / 'first.bin', self.base / 'second.bin'
        predictor, send, receive = machine.predictor, machine._send, machine._receive

        @contextmanager
        def capture(paths, target):
            messages, to_guest, from_guest = [], [], bytearray()

            @contextmanager
            def traced():
                with predictor() as model:
                    def record(stream, data, end):
                        send(stream, data, end)
                        (messages if stream is model else to_guest).append(bytes(data))

                    def observe(stream, n, end):
                        data = receive(stream, n, end)
                        if stream is not model:
                            from_guest.extend(data)
                        return data

                    with patch.object(machine, '_send', record), patch.object(machine, '_receive', observe):
                        yield model

            with patch.object(machine, 'predictor', traced), service.Session(paths) as session:
                try:
                    yield session, to_guest, from_guest
                finally:
                    # The private visit stops at settlement. Continue observing
                    # the public UART through Session.__exit__ (STOP and DONE).
                    self.assertEqual(len(messages), 4)
                    target.write_bytes(b''.join(messages))

        with self.assertRaisesRegex(IOError, 'lost before ACK'), capture([a, b], first) as boot:
            session, first_rx, first_tx = boot
            match = session.vm._match

            def cut(expected, end):
                raw = match(expected, end)
                self.assertEqual(len(raw), machine.RECORD.size)
                raise IOError('lost before ACK')

            with patch.object(session.vm, '_match', cut), patch.object(
                    session.vm, '_send', wraps=session.vm._send) as tx:
                try:
                    session.submit({0: CALL, 1: CANCEL})
                finally:
                    self.assertEqual(tx.call_count, 1)  # Batch only, no ACK.
        self.settled(a, 1, 7)
        self.settled(b, 1, 8)

        # Only the public bytes from the disposable session. With the same
        # initial balances, even the nonce and the paid reply repeat. There
        # is no private book, predictor or account store in this fresh boot.
        header, batch = first_rx
        nonce = int.from_bytes(header[:8], 'little')
        self.assertEqual(machine.RECORD.unpack(first_tx[20:]), (nonce, 1, 0, 3, 42, 1, 7))
        with self.assertRaises(machine.GuestExit) as error, machine.guest(()) as uart:
            end = time.monotonic() + machine.TIMEOUT
            replay = machine._receive(uart, 7, end)
            machine._send(uart, header, end)
            replay += machine._receive(uart, 13, end)
            machine._send(uart, batch, end)
            replay += machine._receive(uart, machine.RECORD.size, end)
            self.assertEqual(replay, first_tx)
            machine._end(uart, end)  # No ACK: no second record, NEXT or DONE.
        self.assertEqual(error.exception.status, b'35\n')

        with capture([b, a], second) as boot:
            restart, second_rx, second_tx = boot
            # First replay the same requests for the same principals in
            # their new slots, then retry the old slot order. Neither is sent.
            self.assertEqual(restart.submit({0: CANCEL, 1: CALL}), {0: REJECT, 1: REJECT})
            self.assertEqual(restart.submit({0: CALL, 1: CANCEL}), {0: REJECT, 1: REJECT})
            self.assertEqual(len(second_rx), 1)  # Header only.
            self.assertEqual(restart.vm.count, 0)
            self.assertEqual(restart.submit({0: CALL | {'epoch': 1},
                                             1: CALL | {'epoch': 1, 'program': 'ff01'}}),
                             {0: RESULT, 1: {'status': 'invalid'}})
            self.assertEqual(restart.vm.count, 2)
        self.settled(b, 2, 7)
        self.settled(a, 2, 5)
        captures = [first, second]
        for name, rx, tx in ((first, first_rx, first_tx), (second, second_rx, second_tx)):
            incoming, outgoing = name.with_suffix('.rx'), name.with_suffix('.tx')
            incoming.write_bytes(b''.join(rx))
            outgoing.write_bytes(tx)
            captures.extend((incoming, outgoing))
        subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/kernel/Restart.lean', *captures],
                       cwd=machine.ROOT, check=True, timeout=45)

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
