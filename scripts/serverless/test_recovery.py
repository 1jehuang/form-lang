"""Run after scripts/serverless.sh: python3 scripts/serverless/test_recovery.py -v.

POSIX process crashes, not power loss or storage rollback. Only the spawned
worker is instrumented. Restarts use unmodified ingress.py and the same DB.
"""
from contextlib import closing
import json
import multiprocessing
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import tempfile
import unittest


INGRESS = Path(__file__).resolve().with_name('ingress.py')
CTX = multiprocessing.get_context('spawn')
TIMEOUT = 60
CALL = {'epoch': 0, 'input': 40, 'program': '0101'}
NEXT = {'epoch': 1, 'input': 10, 'program': '0202'}
REJECT = {'status': 'rejected'}
RESULT = {'status': 'result', 'value': 42}


def worker(path, pipe, stop, barrier):
    sys.path.insert(0, str(INGRESS.parent))
    import ingress

    def checkpoint(stage, value=None):
        if stage == stop:
            pipe.send((stage, value))
            pipe.recv()  # Parent kills us here. No exception unwinding or cleanup.

    if stop == 'before_commit':
        # SQLite traces COMMIT before executing it, after the reservation UPDATE.
        connect = sqlite3.connect

        def traced(*args, **kwargs):
            db = connect(*args, **kwargs)

            def trace(sql):
                if sql.strip().upper() == 'COMMIT':
                    checkpoint('before_commit', db.total_changes)
            db.set_trace_callback(trace)
            return db

        sqlite3.connect = traced

    boots = 0

    def execute(*args):
        nonlocal boots
        checkpoint('reserved')
        boots += 1
        pair = ingress.boot(*args)
        checkpoint('executed', pair)
        return pair

    if barrier is not None:
        barrier.wait(timeout=TIMEOUT)
    reply = ingress.invoke(path, CALL, execute)
    pipe.send((reply, boots))


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.account('private.db')

    def account(self, name):
        path = self.root / name
        subprocess.run([sys.executable, INGRESS, path, '--init-fuel', '4'],
                       check=True, timeout=TIMEOUT)
        self.assertEqual(path.stat().st_mode & 0o077, 0)
        return path

    def restart(self, path, *requests):
        data = ''.join(json.dumps(r) + '\n' for r in requests)
        out = subprocess.check_output([sys.executable, INGRESS, path], input=data,
                                      text=True, timeout=TIMEOUT)
        return [json.loads(line) for line in out.splitlines()]

    def state(self, epoch, fuel, rate=None):
        with closing(sqlite3.connect(self.path.as_uri() + '?mode=rw', uri=True)) as db:
            self.assertEqual(db.execute('PRAGMA integrity_check').fetchall(), [('ok',)])
            self.assertEqual(db.execute('SELECT epoch,fuel FROM lane').fetchall(),
                             [(str(epoch), str(fuel))])
            if epoch:
                rows = db.execute('SELECT updated,credit FROM rate').fetchall()
                self.assertEqual(len(rows), 1)
                if rate is not None:
                    self.assertEqual(rows, rate)
                return rows

    def start(self, stop=None, barrier=None):
        parent, child = CTX.Pipe()
        self.addCleanup(parent.close)
        with child:
            proc = CTX.Process(target=worker, args=(self.path, child, stop, barrier))
            proc.start()

        def cleanup():
            if proc.is_alive():
                proc.kill()
            proc.join(TIMEOUT)
            proc.close()
        self.addCleanup(cleanup)
        return proc, parent

    def receive(self, pipe):
        self.assertTrue(pipe.poll(TIMEOUT), 'worker failed to reach checkpoint')
        return pipe.recv()

    def crash(self, proc):
        proc.kill()
        proc.join(TIMEOUT)
        self.assertEqual(proc.exitcode, -signal.SIGKILL)

    def test_uncommitted_reservation_rolls_back(self):
        proc, pipe = self.start('before_commit')
        stage, changes = self.receive(pipe)
        self.assertEqual(stage, 'before_commit')
        self.assertGreater(changes, 0)
        self.crash(proc)
        self.state(0, 4)
        self.assertEqual(self.restart(self.path, CALL, CALL), [RESULT, REJECT])
        self.state(1, 2)

    def check_replay(self):
        rate = self.state(1, 2)
        # Reject the old ticket even with a changed, affordable payload or cancellation.
        self.assertEqual(self.restart(self.path, CALL, NEXT | {'epoch': 0},
                                      {'epoch': 0, 'cancel': True}, NEXT | {'program': '020202'}),
                         [REJECT] * 4)
        self.state(1, 2, rate)
        self.assertEqual(self.restart(self.path, NEXT), [{'status': 'result', 'value': 8}])
        self.state(2, 0)
        self.assertEqual(self.restart(self.path, NEXT | {'epoch': 2},
                                      {'epoch': 2, 'cancel': True}),
                         [REJECT, {'status': 'cancelled'}])
        self.assertEqual(self.restart(self.path, {'epoch': 2, 'cancel': True}), [REJECT])
        self.state(3, 0)

    def test_reserved_crash_and_busy_lane(self):
        proc, pipe = self.start('reserved')
        self.assertEqual(self.receive(pipe), ('reserved', None))
        rate = self.state(1, 2)
        self.assertEqual(self.restart(self.path, NEXT, {'epoch': 1, 'cancel': True}),
                         [REJECT, REJECT])
        # The lock must be account-local. A different lane can really boot now.
        self.assertEqual(self.restart(self.account('other.db'), CALL), [RESULT])
        self.crash(proc)
        self.state(1, 2, rate)
        self.check_replay()

    def test_lost_guest_result(self):
        proc, pipe = self.start('executed')
        self.assertEqual(self.receive(pipe), ('executed', [42, 255]))
        self.crash(proc)
        self.check_replay()

    def test_process_race(self):
        gate = CTX.Barrier(6)
        contenders = [self.start(barrier=gate) for _ in range(gate.parties)]
        outcomes = []
        for proc, pipe in contenders:
            outcomes.append(self.receive(pipe))
            proc.join(TIMEOUT)
            self.assertEqual(proc.exitcode, 0)
        self.assertCountEqual(outcomes, [(RESULT, 1)] + [(REJECT, 0)] * 5)
        self.check_replay()


if __name__ == '__main__':
    unittest.main()
