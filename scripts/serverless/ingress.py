"""Serialized private stdin adapter. Run under a trusted per-tenant supervisor.

One protected account file per lane. No caller-selected identity, shared
socket, host code compilation, or automatic recovery of missing state.
Reservations are durable before execution: a crash may lose a response but
cannot authorize replay from the same account. Trusted storage must exclude
rollback and concurrent replacement of the database.
"""
import argparse
import fcntl
import json
import time
from pathlib import Path
import sqlite3
import subprocess
import sys
from contextlib import closing

from paired import boot, lane_lock, ROOT

IMAGE = ROOT / '.lake/serverless/paired.elf'
MAX = (1 << 64) - 1
# Integer token bucket: 8 immediate calls, then one per second. Accounted
# separately from VM fuel so zero-length calls and cancellations are bounded.
PERIOD = 1_000_000_000
BURST = 8


def init(path, fuel):
    if type(fuel) is not int or not 0 <= fuel <= MAX:
        raise ValueError('fuel must be a u64')
    path.touch(mode=0o600, exist_ok=False)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute('CREATE TABLE lane(id INTEGER PRIMARY KEY CHECK(id=1), epoch TEXT NOT NULL, fuel TEXT NOT NULL)')
        db.execute('INSERT INTO lane VALUES(1,?,?)', ('0', str(fuel)))


def invoke(path, request, execute=boot):
    if type(request) is not dict or set(request) not in (
            {'epoch', 'input', 'program'}, {'epoch', 'cancel'}):
        return {'status': 'rejected'}
    cancel = 'cancel' in request
    epoch = request['epoch']
    if type(epoch) is not int or not 0 <= epoch < MAX:
        return {'status': 'rejected'}
    if cancel:
        if request['cancel'] is not True:
            return {'status': 'rejected'}
        program = b''
    else:
        arg, code = request['input'], request['program']
        if (type(arg) is not int or not 0 <= arg <= 255 or type(code) is not str
                or len(code) > 512 or any(ch not in '0123456789abcdefABCDEF' for ch in code)
                or len(code) % 2):
            return {'status': 'rejected'}
        program = bytes.fromhex(code)
    # Dedicated advisory lock spans both reservation and execution. Never
    # hold a SQLite transaction while booting a VM. Fail closed on contention.
    with path.with_suffix(path.suffix + '.busy').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return {'status': 'rejected'}
        # Guardians inherit this same open file description. Close our copy
        # rather than LOCK_UN, which would also release their lock.
        token = lane_lock.set(lock)
        try:
            return _reserved(path, epoch, cancel, program, request.get('input'), execute)
        finally:
            lane_lock.reset(token)


def _reserved(path, epoch, cancel, program, arg, execute):
    uri = path.resolve().as_uri() + '?mode=rw'
    with closing(sqlite3.connect(uri, uri=True)) as db, db:
        db.execute('PRAGMA synchronous=FULL')
        db.execute('BEGIN IMMEDIATE')
        current, fuel = map(int, db.execute('SELECT epoch, fuel FROM lane WHERE id=1').fetchone())
        if epoch != current or len(program) > fuel:
            return {'status': 'rejected'}
        db.execute('CREATE TABLE IF NOT EXISTS rate(id INTEGER PRIMARY KEY CHECK(id=1), '
                   'updated INTEGER NOT NULL, credit INTEGER NOT NULL)')
        now = time.time_ns()
        updated, credit = db.execute('SELECT updated, credit FROM rate WHERE id=1').fetchone() or (now, BURST*PERIOD)
        # A backward clock step must not grant extra tokens.
        credit = min(BURST*PERIOD, credit + max(0, now - updated))
        if credit < PERIOD:
            return {'status': 'rejected'}
        db.execute('INSERT OR REPLACE INTO rate VALUES(1,?,?)', (max(now, updated), credit-PERIOD))
        db.execute('UPDATE lane SET epoch=?,fuel=? WHERE id=1',
                   (str(epoch + 1), str(fuel - len(program))))
    if cancel:
        return {'status': 'cancelled'}
    # Guest B is a fixed sentinel. Never return peer results to the caller.
    answer, probe = execute(IMAGE, (arg, program, len(program)), (0, b'\x02', 1))
    if probe != 255:
        raise RuntimeError('peer sentinel failed')
    return {'status': 'invalid'} if answer is None else {'status': 'result', 'value': answer}


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate field')
    return obj


def serve(path, stream):
    # Bound parser work per session, even when nothing is admitted.
    for _ in range(1024):
        line = stream.readline(1025)
        if not line:
            return
        if len(line) > 1024 or not line.endswith(b'\n'):
            raise SystemExit('oversize or incomplete record')
        try:
            req = json.loads(line.decode('ascii'), object_pairs_hook=unique)
        except (ValueError, RecursionError):
            req = None
        try:
            reply = invoke(path, req)
        except (RuntimeError, subprocess.SubprocessError, OSError):
            # Do not expose serial diagnostics to an untrusted caller.
            reply = {'status': 'execution_error'}
        print(json.dumps(reply), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('account', type=Path)
    p.add_argument('--init-fuel', type=int)
    args = p.parse_args()
    if args.init_fuel is not None:
        init(args.account, args.init_fuel)
    else:
        serve(args.account, sys.stdin.buffer)
