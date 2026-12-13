"""Linux process loss, NOT power loss: python3 scripts/serverless/test_powercuts.py -v.

Only the throwaway writer gets the sync probe. The kernel and its page cache
survive SIGKILL. These tests require cc, procfs and dynamically linked SQLite
with the Unix DELETE journal and EXTRA sync sequence. No guest or service.
"""
from contextlib import closing
import hashlib
import os
from pathlib import Path
import signal
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from anchor import Anchor
from ingress import BURST, PERIOD, init, invoke

HERE = Path(__file__).resolve().parent
CALL = {'epoch': 0, 'input': 41, 'program': '01'}
CANCEL = {'epoch': 0, 'cancel': True}
REJECT = {'status': 'rejected'}

# Observe native SQLite syncs too, not just Python's os.fsync. Report each
# boundary through an unbuffered pipe before dying, without unwinding Python
# or SQLite. A missed sync, failed syscall or early execution fails the trace.
PROBE = r'''
#define _GNU_SOURCE
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>

static void checkpoint(const char *when, int fd) {
    static int count;
    char link[64], path[PATH_MAX];
    snprintf(link, sizeof link, "/proc/self/fd/%d", fd);
    ssize_t n = readlink(link, path, sizeof path);
    if (n < 0 || n == sizeof path) _exit(90);
    path[n] = 0;
    dprintf(STDOUT_FILENO, "%s %s\n", when, path);
    if (++count == atoi(getenv("CUT_AT"))) kill(getpid(), SIGKILL);
}
static int sync_file(int fd, long number) {
    checkpoint("before", fd);
    int rc = syscall(number, fd);
    if (!rc) checkpoint("after", fd);
    return rc;
}
int fsync(int fd) { return sync_file(fd, SYS_fsync); }
int fdatasync(int fd) { return sync_file(fd, SYS_fdatasync); }
'''

WRITER = '''
from pathlib import Path
import sys
import ingress

def execute(*args):
    print('executed', flush=True)
    return 42, 255

path = Path(sys.argv[1])
ingress.time.time_ns = lambda: 123456789
if sys.argv[2] == 'init':
    ingress.init(path, 2)
else:
    print(ingress.invoke(path, {'epoch': 0, 'input': 41, 'program': '01'}, execute), flush=True)
'''


class PowerCuts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=HERE.parents[1])
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.probe = cls.root / 'sync.so'
        subprocess.run(['cc', '-shared', '-fPIC', '-x', 'c', '-', '-o', cls.probe],
                       input=PROBE, text=True, check=True, timeout=15,
                       env=os.environ | {'TMPDIR': tmp.name})

    def fixture(self):
        base = Path(tempfile.mkdtemp(dir=self.root))
        trusted = base / 'trusted'
        trusted.mkdir(mode=0o700)
        storage = base / 'accounts'
        storage.mkdir(mode=0o700)
        self.path = storage / 'lane.db'
        self.journal = storage / 'lane.db-journal'
        self.record = trusted / hashlib.sha256(os.fsencode(self.path)).hexdigest()
        self.publish = [self.record.with_suffix('.new'), trusted]
        self.commit = [self.journal, storage, self.journal, self.path, storage]
        return patch.dict(os.environ, FORM_ANCHOR_ROOT=str(trusted))

    def crash(self, action, sequence, index, after):
        trace = [f'{when} {path}' for path in sequence for when in ('before', 'after')]
        stop = 2 * index + 1 + after
        env = os.environ | {'LD_PRELOAD': str(self.probe), 'CUT_AT': str(stop)}
        child = subprocess.run([sys.executable, '-B', '-c', WRITER, self.path, action],
                               cwd=HERE, env=env, text=True, capture_output=True, timeout=15)
        self.assertEqual(child.stdout.splitlines(), trace[:stop], child.stderr)
        self.assertEqual(child.returncode, -signal.SIGKILL, child.stderr)

    def reject(self, *requests):
        for req in requests:
            self.assertEqual(invoke(self.path, req, lambda *_: self.fail('executed')), REJECT)

    def state(self):
        with closing(sqlite3.connect(self.path.as_uri() + '?mode=rw', uri=True)) as db:
            self.assertEqual(db.execute('PRAGMA integrity_check').fetchall(), [('ok',)])
            lane, = db.execute('SELECT account,epoch,fuel FROM lane')
            rate = db.execute('SELECT updated,credit FROM rate').fetchone()
            return (*lane, rate)

    def pair(self, old, new):
        body = old + new
        self.assertEqual(self.record.read_bytes(), body + hashlib.sha256(body).digest())

    def test_provisioning(self):
        # A permanent lock marker blocks re-enrollment even if the DB is
        # missing. Only a visible, matching initial record permits use.
        phases = ['marker', 'journal', 'journal-dir', 'journal-header', 'database',
                  'unlink-dir', 'account-dir', 'initial-file', 'initial-dir']
        for index, phase in enumerate(phases):
            for after in (False, True):
                with self.subTest(phase=phase, after=after), self.fixture():
                    sequence = [self.record.parent, *self.commit, self.path.parent, *self.publish]
                    self.crash('init', sequence, index, after)
                    self.assertTrue(self.record.with_suffix('.lock').is_file())
                    if phase == 'initial-dir':
                        self.assertEqual(invoke(self.path, CANCEL), {'status': 'cancelled'})
                        self.reject(CALL, CANCEL)
                    else:
                        self.assertFalse(self.record.exists())
                        self.reject(CALL, CANCEL)
                    self.path.unlink(missing_ok=True)
                    with self.assertRaises(FileExistsError):
                        init(self.path, 2)
                    self.assertFalse(self.path.exists())

    def test_interrupted_recovery(self):
        for index, phase in enumerate(['recovery-file', 'recovery-dir']):
            for after in (False, True):
                with self.subTest(phase=phase, after=after), self.fixture():
                    init(self.path, 2)
                    snapshot = self.path.read_bytes()
                    # Die with a committed DB but only a pending anchor. A
                    # matching epoch alone must not let recovery bless a refund.
                    sequence = self.publish + self.commit
                    self.crash('call', sequence, len(sequence)-1, True)
                    pending = self.record.read_bytes()
                    latest = self.path.read_bytes()
                    with closing(sqlite3.connect(self.path)) as db, db:
                        db.execute("UPDATE lane SET fuel='2'")
                    self.reject(CALL | {'epoch': 1}, CANCEL | {'epoch': 1})
                    self.assertEqual(self.record.read_bytes(), pending)
                    self.path.write_bytes(latest)
                    # Replaying epoch zero first has to settle the pending pair.
                    self.crash('call', self.publish, index, after)
                    self.reject(CALL, CANCEL)
                    digest = Anchor(self.path).digest(self.state())
                    self.pair(digest, digest)
                    self.path.write_bytes(snapshot)
                    self.reject(CALL, CANCEL)
                    self.pair(digest, digest)
                    self.path.write_bytes(latest)
                    self.assertEqual(invoke(self.path, CANCEL | {'epoch': 1}), {'status': 'cancelled'})

    def test_reservation(self):
        phases = ['prepare-file', 'prepare-dir', 'journal', 'journal-dir', 'journal-header',
                  'database', 'unlink-dir', 'settle-file', 'settle-dir']
        for index, phase in enumerate(phases):
            for after in (False, True):
                with self.subTest(phase=phase, after=after), self.fixture():
                    init(self.path, 2)
                    snapshot = self.path.read_bytes()
                    initial = self.state()
                    account = initial[0]
                    self.assertEqual(initial[1:], ('0', '2', None))
                    charged = (account, '1', '1', (123456789, (BURST-1)*PERIOD))
                    anchor = Anchor(self.path)
                    old = anchor.digest(initial)
                    new = anchor.digest(charged)
                    self.crash('call', self.publish + self.commit + self.publish, index, after)
                    # rename precedes directory sync. DELETE commit is journal
                    # removal, NOT the main DB sync: even its after-cut rolls back.
                    self.pair(new if phase == 'settle-dir' else old,
                              old if phase == 'prepare-file' else new)
                    committed = phase in ('unlink-dir', 'settle-file', 'settle-dir')
                    self.assertEqual(self.journal.exists(), not committed)
                    # Let ingress itself be the first opener of any hot journal.
                    self.reject(CANCEL | {'epoch': 9})
                    self.assertEqual(self.state(), charged if committed else initial)
                    digest = new if committed else old
                    self.pair(digest, digest)
                    if not committed:
                        self.assertEqual(invoke(self.path, CALL, lambda *_: (42, 255)),
                                         {'status': 'result', 'value': 42})
                    self.reject(CALL, CANCEL)
                    latest = self.path.read_bytes()
                    sealed = self.record.read_bytes()
                    self.path.write_bytes(snapshot)
                    self.reject(CALL, CANCEL, CALL | {'epoch': 1})
                    self.assertEqual(self.path.read_bytes(), snapshot)
                    self.assertEqual(self.record.read_bytes(), sealed)
                    self.path.write_bytes(latest)
                    self.assertEqual(invoke(self.path, CANCEL | {'epoch': 1}), {'status': 'cancelled'})
                    self.assertEqual(self.state()[:3], (account, '2', '1'))


if __name__ == '__main__':
    unittest.main()
