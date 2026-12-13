"""Offline SQLite restores and real process death with a separate trusted root."""
from contextlib import closing
import multiprocessing
import os
from pathlib import Path
import signal
import sqlite3
import sys
import tempfile
import unittest
from unittest.mock import patch

from anchor import Anchor
from ingress import init, invoke

CALL = {'epoch': 0, 'input': 41, 'program': '01'}
CANCEL = {'epoch': 0, 'cancel': True}
REJECT = {'status': 'rejected'}
RESULT = {'status': 'result', 'value': 42}


def interrupt(path, record, stage):
    # Child-only audit hook observes real atomic replacements. No mocked
    # SQLite, fsync, rename, or production crash switches.
    def audit(event, args):
        if event == 'os.rename' and args[1] == str(record):
            data = Path(args[0]).read_bytes()
            if data[:32] == data[32:64]:  # settling after SQLite COMMIT
                if stage == 'error':
                    raise OSError('cannot publish')
                if stage == 'settle':
                    os.kill(os.getpid(), signal.SIGKILL)

    def execute(*_):
        path.with_suffix('.executed').touch(exist_ok=False)
        os.kill(os.getpid(), signal.SIGKILL)

    sys.addaudithook(audit)
    if invoke(path, CALL, execute) != REJECT or stage != 'error':
        raise AssertionError('unexpected return from reservation')


class Rollback(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        protected = root / 'trusted'
        protected.mkdir(mode=0o700)
        env = patch.dict(os.environ, FORM_ANCHOR_ROOT=str(protected))
        env.start()
        self.addCleanup(env.stop)
        storage = root / 'restorable'
        storage.mkdir()
        self.path = storage / 'lane.db'
        init(self.path, 2)
        self.initial = self.path.read_bytes()
        self.record = Anchor(self.path).record
        self.assertEqual(self.record.parent, protected)
        self.assertEqual(self.record.stat().st_mode & 0o077, 0)

    def reject(self, *requests):
        for req in requests:
            self.assertEqual(invoke(self.path, req, lambda *_: self.fail('booted')), REJECT)

    def spend(self, epoch):
        self.assertEqual(invoke(self.path, CALL | {'epoch': epoch}, lambda *_: (42, 255)), RESULT)

    def test_restore_before_spend_and_cancel(self):
        self.spend(0)
        after_call = self.path.read_bytes()
        self.assertEqual(invoke(self.path, CANCEL | {'epoch': 1}), {'status': 'cancelled'})
        latest = self.path.read_bytes()
        sealed = self.record.read_bytes()
        for epoch, snapshot in enumerate([self.initial, after_call]):
            self.path.write_bytes(snapshot)
            self.reject(CALL | {'epoch': epoch}, CANCEL | {'epoch': epoch}, CALL | {'epoch': 2})
            self.assertEqual(self.record.read_bytes(), sealed)
            self.assertEqual(self.path.read_bytes(), snapshot)
        self.path.write_bytes(latest)
        self.spend(2)
        self.reject(CALL | {'epoch': 3})  # no fuel refund

    def test_same_epoch_edits(self):
        self.spend(0)
        original = self.path.read_bytes()
        for sql in ["UPDATE lane SET fuel='2'", 'DELETE FROM rate',
                    'UPDATE rate SET credit=credit+1', 'UPDATE rate SET updated=updated-1']:
            with self.subTest(sql=sql), closing(sqlite3.connect(self.path)) as db:
                with db:
                    db.execute(sql)
                self.reject(CALL | {'epoch': 1}, CANCEL | {'epoch': 1})
            self.path.write_bytes(original)
        self.spend(1)

    def test_account_substitution(self):
        other = self.path.with_name('other.db')
        init(other, 2)
        self.path.write_bytes(other.read_bytes())
        self.reject(CALL, CANCEL)
        self.record.write_bytes(Anchor(other).record.read_bytes())
        self.reject(CALL, CANCEL)
        self.assertEqual(invoke(other, CANCEL), {'status': 'cancelled'})

    def test_missing_or_corrupt(self):
        self.path.unlink()
        self.reject(CALL)
        with self.assertRaises(FileExistsError):
            init(self.path, 2)
        self.path.touch(mode=0o600)
        self.path.write_bytes(b'broken sqlite')
        self.reject(CALL)
        self.path.write_bytes(self.initial)
        self.record.write_bytes(self.record.read_bytes()[:-1])
        self.reject(CALL, CANCEL)
        self.record.unlink()
        self.reject(CALL, CANCEL)
        self.assertFalse(self.record.exists())
        self.path.unlink()
        self.reject(CALL)
        with self.assertRaises(FileExistsError):
            init(self.path, 2)
        self.assertFalse(self.path.exists())

    def test_unsafe_root_and_failed_prepare(self):
        self.record.parent.chmod(0o755)
        self.reject(CALL, CANCEL)
        self.record.parent.chmod(0o700)
        debris = self.record.with_suffix('.new')
        debris.mkdir()
        self.reject(CALL, CANCEL)
        debris.rmdir()
        self.assertEqual(self.path.read_bytes(), self.initial)
        self.spend(0)

    def crash(self, stage):
        proc = multiprocessing.get_context('spawn').Process(
            target=interrupt, args=(self.path, self.record, stage))
        proc.start()
        try:
            proc.join(15)
            self.assertEqual(proc.exitcode, 0 if stage == 'error' else -signal.SIGKILL)
        finally:
            if proc.is_alive():
                proc.kill()
                proc.join()
            proc.close()
        self.assertEqual(self.path.with_suffix('.executed').exists(), stage == 'execute')
        with closing(sqlite3.connect(self.path)) as db:
            self.assertEqual(db.execute('SELECT epoch,fuel FROM lane').fetchall(), [('1', '1')])

    def test_kill_after_commit_before_anchor(self):
        self.crash('settle')
        committed = self.path.read_bytes()
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute("UPDATE lane SET fuel='2'")
        self.reject(CALL | {'epoch': 1}, CANCEL | {'epoch': 1})
        self.path.write_bytes(committed)
        self.reject(CALL, CANCEL)
        # Even a rejected replay must finish recovery of the committed side.
        self.path.write_bytes(self.initial)
        self.reject(CALL, CANCEL)
        self.path.write_bytes(committed)
        self.spend(1)

    def test_publish_failure_never_executes(self):
        self.crash('error')
        self.reject(CALL, CANCEL)
        self.spend(1)

    def test_kill_after_execution_then_restore(self):
        self.crash('execute')
        latest = self.path.read_bytes()
        self.path.write_bytes(self.initial)
        self.reject(CALL, CANCEL)
        self.path.write_bytes(latest)
        self.spend(1)


if __name__ == '__main__':
    unittest.main()
