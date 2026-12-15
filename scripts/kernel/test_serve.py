"""Run python3 -B scripts/kernel/test_serve.py after building the resident guest."""
import array
from contextlib import closing
import json
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import serve
from ingress import init

CANCEL = b'{"epoch":0,"cancel":true}'
CALL = {'epoch': 0, 'input': 41, 'program': '01'}
RESULT = {'status': 'result', 'value': 42}
REJECT = {'status': 'rejected'}


class SocketIngress(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        anchors = self.root / 'anchors'
        anchors.mkdir(mode=0o700)
        env = patch.dict(os.environ, FORM_ANCHOR_ROOT=str(anchors))
        env.start()
        self.addCleanup(env.stop)
        self.uid = os.getuid()
        self.other = self.uid ^ 1
        for uid in (self.uid, self.other):
            init(self.path(uid), 1024)
        self.listener = socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        self.addCleanup(self.listener.close)
        self.address = str(self.root / 'sock')
        self.listener.bind(self.address)
        self.listener.listen(2 * serve.MAX_PEERS)

    def path(self, uid):
        return self.root / f'{uid}.db'

    def client(self, record=None):
        peer = socket.socket(socket.AF_UNIX, socket.SOCK_SEQPACKET)
        self.addCleanup(peer.close)
        peer.settimeout(20)
        peer.connect(self.address)
        if isinstance(record, dict):
            record = json.dumps(record).encode('ascii')
        if record is not None:
            peer.send(record)
        return peer

    def reply(self, client, expected):
        self.assertEqual(json.loads(client.recv(1024)), expected)
        self.assertEqual(client.recv(1), b'')

    def fake(self, answer, *, turns=1, uids=None):
        uids = uids or [self.uid]
        calls = []

        def submit(requests):
            calls.append(requests)
            return answer(requests) if callable(answer) else answer

        # A finite lease also bounds a failed test that makes no progress.
        with patch.object(serve, 'Session') as start, patch.object(
                serve, 'DRAIN_AFTER', 2 if turns else .05):
            session = start.return_value.__enter__.return_value
            session.submit.side_effect = submit
            try:
                serve.run(self.listener, self.root, uids, lambda: turns and len(calls) >= turns)
            finally:
                start.assert_called_once_with([self.path(uid) for uid in uids])
                start.return_value.__exit__.assert_called_once()
                self.assertEqual(len(calls), turns)
        return calls

    def test_activation_and_uid_checks(self):
        overflow = int(Path('/proc/sys/kernel/overflowuid').read_text())
        with patch.object(serve, 'Session') as start:
            for uids in ([], [1, 1], [True], [-1], [overflow], [0xffffffff], list(range(17))):
                with self.assertRaises(ValueError):
                    serve.run(self.listener, self.root, uids)
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as stream:
                stream.bind(str(self.root / 'stream'))
                stream.listen(1)
                with self.assertRaises(ValueError):
                    serve.run(stream, self.root, [self.uid])
            a, b = socket.socketpair(socket.AF_UNIX, socket.SOCK_SEQPACKET)
            with a, b, self.assertRaises(ValueError):
                serve.run(a, self.root, [self.uid])
            self.root.chmod(0o755)
            with self.assertRaises(PermissionError):
                serve.run(self.listener, self.root, [self.uid])
            start.assert_not_called()

    def test_unlisted_peer_and_lease_drain(self):
        # The caller has a valid private account, but no authorized slot.
        peer = self.client(CALL)
        self.fake(None, turns=0, uids=[self.other])
        self.reply(peer, REJECT)

    def test_framing_identity_and_pre_submit_abandonment(self):
        bad = [self.client(data) for data in (
            b'{"epoch":0', b'\xff', b'[]', b'[' * 1024, CANCEL + b' ' * 1024,
            b'{"epoch":0,"epoch":0,"cancel":true}', CALL | {'owner': 0},
            CALL | {'uid': self.other}, {'epoch': 0, 'bitset': '12'})]
        rights = self.client()
        rights.sendmsg([CANCEL], [(socket.SOL_SOCKET, socket.SCM_RIGHTS,
                                    array.array('i', [rights.fileno()]))])
        twice = self.client(CANCEL)
        twice.send(b'cancel')
        closed = self.client(CANCEL)
        closed.shutdown(socket.SHUT_WR)
        self.client(CALL).close()
        good = self.client(CANCEL.ljust(serve.MAX_RECORD))
        open_fds = len(os.listdir('/proc/self/fd'))
        calls = self.fake({0: {'status': 'cancelled'}})
        self.assertEqual(len(os.listdir('/proc/self/fd')), open_fds)
        self.assertEqual(calls, [{0: {'epoch': 0, 'cancel': True}}])
        for peer in [*bad, rights, twice, closed]:
            self.reply(peer, REJECT)
        self.reply(good, {'status': 'cancelled'})

    def test_fair_turns_and_private_replies(self):
        # Model a second credential for multi-slot routing. The single-UID
        # tests, including the real guest, all use actual SO_PEERCRED.
        clients = [self.client(CALL | {'input': n}) for n in range(5)]
        identities = [self.path(self.uid)] * 3 + [self.path(self.other)] * 2
        accepted = []

        def reversed_replies(batch):
            accepted.append(auth.call_count)
            return {i: RESULT | {'value': batch[i]['input']} for i in reversed(batch)}

        with patch.object(serve, 'MAX_PEERS', 4), patch.object(
                serve, 'account', side_effect=identities) as auth:
            calls = self.fake(reversed_replies, turns=2, uids=[self.uid, self.other])
        self.assertEqual(accepted, [4, 5])  # Even a refusal counts towards the turn limit.
        self.assertEqual([[batch[i]['input'] for i in (0, 1)] for batch in calls], [[0, 3], [1, 4]])
        for n, peer in enumerate(clients):
            self.reply(peer, REJECT if n == 2 else RESULT | {'value': n})

    def test_saturated_idle_clients_expire(self):
        stalled = [self.client() for _ in range(serve.MAX_PEERS)]
        ready = self.client(CALL)

        def submit(_):
            # The next connection can enter as soon as the oldest expires.
            # Later peers need not all reach their deadlines in that turn.
            stalled[0].setblocking(False)
            self.assertEqual(stalled[0].recv(1), b'')
            return {0: RESULT}

        with patch.object(serve, 'PEER_TIMEOUT', .1):
            self.fake(submit)
        self.reply(ready, RESULT)
        for peer in stalled:
            self.assertEqual(peer.recv(1), b'')

    def test_post_submit_abandonment_and_stop(self):
        idle = self.client()
        first = self.client(CALL)
        second = self.client(CALL | {'epoch': 1})

        def submit(requests):
            if requests[0]['epoch'] == 0:
                # Too late to undo this job. Lose only its response.
                first.send(b'cancel')
            return {0: RESULT}

        self.fake(submit, turns=2)
        self.assertEqual(first.recv(1), b'')
        self.reply(second, RESULT)  # In-flight at stop, allowed to finish.
        self.assertEqual(idle.recv(1), b'')

    def test_uncertain_or_stale_replies_fail_closed(self):
        def failed(_):
            raise TimeoutError('private diagnostic')

        for answer in (failed, {}, {1: RESULT}, {False: RESULT}, {0: {'status': 'cancelled'}},
                       {0: RESULT | {'fuel': 3}}, {0: RESULT | {'value': 256}}):
            with self.subTest(answer=answer):
                peer = self.client(CALL)
                idle = self.client()
                with self.assertRaises((TimeoutError, RuntimeError)):
                    self.fake(answer)
                self.assertEqual(peer.recv(1), b'')
                self.assertEqual(idle.recv(1), b'')

    def test_no_partial_release_of_a_bad_batch(self):
        uids = [self.uid, self.other]
        peers = [self.client(CALL), self.client(CANCEL)]
        with patch.object(serve, 'account', side_effect=[self.path(uid) for uid in uids]):
            with self.assertRaises(RuntimeError):
                self.fake({0: RESULT, 1: RESULT}, uids=uids)  # Stale result on a cancellation.
        for peer in peers:
            self.assertEqual(peer.recv(1), b'')

    def test_account_failure_exits_without_diagnostics(self):
        self.path(self.uid).chmod(0o644)
        argv = [sys.executable, '-B', Path(serve.__file__), self.root, str(self.uid)]
        host = subprocess.run(argv, stdin=self.listener, capture_output=True, timeout=5)
        self.assertNotEqual(host.returncode, 0)
        self.assertEqual((host.stdout, host.stderr), (b'', b'resident service stopped\n'))

    def test_real_resident_on_fd_zero(self):
        # Put the real UID second. An injected owner must not charge slot 0.
        argv = [sys.executable, '-B', Path(serve.__file__), self.root,
                str(self.other), str(self.uid)]
        idle = self.client()
        with subprocess.Popen(argv, stdin=self.listener, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as host:
            self.listener.close()
            try:
                self.reply(self.client(CALL | {'owner': 0}), REJECT)
                self.reply(self.client(CALL | {'epoch': False}), REJECT)
                first = {'epoch': 0, 'bitset': '101001'}
                self.reply(self.client(first), RESULT | {'value': 3})
                children = Path(f'/proc/{host.pid}/task/{host.pid}/children')
                before = children.read_text().split()
                self.assertTrue(before)
                self.reply(self.client(first), REJECT)
                self.reply(self.client({'epoch': 1, 'cancel': True}), {'status': 'cancelled'})
                hamming = {'epoch': 2, 'hamming': ['ab55', 'a0ff']}
                self.reply(self.client(hamming), RESULT | {'value': 7})
                self.reply(self.client(CALL | {'epoch': 3, 'program': 'ff'}), {'status': 'invalid'})
                self.reply(self.client(CALL | {'epoch': 4}), RESULT)
                self.assertEqual(children.read_text().split(), before)
                host.terminate()
                self.assertEqual(host.communicate(timeout=30), (b'', b''))
                self.assertEqual(host.returncode, 0)
                self.assertEqual(idle.recv(1), b'')
            finally:
                if host.poll() is None:
                    host.kill()
        for uid, expected in ((self.uid, ('5', '1000')), (self.other, ('0', '1024'))):
            with closing(sqlite3.connect(self.path(uid))) as db:
                self.assertEqual(db.execute('SELECT epoch, fuel FROM lane').fetchone(), expected)


if __name__ == '__main__':
    unittest.main()
