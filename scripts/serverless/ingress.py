"""Serialized private stdin adapter. Run under a trusted per-tenant supervisor.

One protected account file per lane. No caller-selected identity, shared
socket, host code compilation, or automatic recovery of missing state.
Reservations are durable before execution: a crash may lose a response but
cannot authorize replay from the same account. Independently protect the
non-rollback FORM_ANCHOR_ROOT (see anchor.py). Never restore it with SQLite.
"""
import argparse
import fcntl
import json
import secrets
import sqlite3
import subprocess
import sys
import time
from contextlib import closing
from pathlib import Path

from anchor import Anchor, check_private, sync_dir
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
    if path.exists():
        raise FileExistsError(path)
    anchor = Anchor(path, create=True)
    path.touch(mode=0o600, exist_ok=False)
    with anchor.lock.open('rb') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        with closing(sqlite3.connect(path)) as db, db:
            db.execute('PRAGMA synchronous=EXTRA')
            db.execute('BEGIN IMMEDIATE')
            db.execute('CREATE TABLE lane(id INTEGER PRIMARY KEY CHECK(id=1), '
                       'account TEXT NOT NULL, epoch TEXT NOT NULL, fuel TEXT NOT NULL)')
            db.execute('INSERT INTO lane VALUES(1,?,?,?)', (secrets.token_hex(32), '0', str(fuel)))
            db.execute('CREATE TABLE rate(id INTEGER PRIMARY KEY CHECK(id=1), '
                       'updated INTEGER NOT NULL, credit INTEGER NOT NULL)')
            current = anchor.digest(_state(db))
        sync_dir(path.parent)
        anchor.publish(current, current)


def _state(db):
    lane, = db.execute('SELECT account, epoch, fuel FROM lane WHERE id=1')
    rate = db.execute('SELECT updated, credit FROM rate WHERE id=1').fetchone()
    return (*lane, rate)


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
    try:
        anchor = Anchor(path)
        lock = anchor.lock.open('rb')
    except (OSError, ValueError):
        return {'status': 'rejected'}
    with lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            if not _reserve(path, anchor, epoch, len(program)):
                return {'status': 'rejected'}
        except (OSError, sqlite3.Error, ValueError, TypeError, OverflowError):
            return {'status': 'rejected'}
        if cancel:
            return {'status': 'cancelled'}
        # Guardians inherit this same open file description. Close our copy
        # rather than LOCK_UN, which would also release their lock.
        token = lane_lock.set(lock)
        try:
            answer, probe = execute(IMAGE, (arg, program, len(program)), (0, b'\x02', 1))
        finally:
            lane_lock.reset(token)
        if probe != 255:
            raise RuntimeError('peer sentinel failed')
        return {'status': 'invalid'} if answer is None else {'status': 'result', 'value': answer}


def _reserve(path, anchor, epoch, cost):
    check_private(path)
    uri = path.resolve().as_uri() + '?mode=rw'
    with closing(sqlite3.connect(uri, uri=True)) as db, db:
        db.execute('PRAGMA synchronous=EXTRA')
        db.execute('BEGIN IMMEDIATE')
        state = _state(db)
        current = anchor.digest(state)
        anchor.recover(current)
        account, ticket, balance, bucket = state
        fuel = int(balance)
        if ticket != str(epoch) or cost > fuel:
            return False
        now = time.time_ns()
        updated, credit = bucket or (now, BURST*PERIOD)
        # A backward clock step must not grant extra tokens.
        credit = min(BURST*PERIOD, credit + max(0, now - updated))
        if credit < PERIOD:
            return False
        rate = (max(now, updated), credit-PERIOD)
        ticket, balance = str(epoch + 1), str(fuel - cost)
        db.execute('INSERT OR REPLACE INTO rate VALUES(1,?,?)', rate)
        db.execute('UPDATE lane SET epoch=?,fuel=? WHERE id=1', (ticket, balance))
        successor = anchor.digest((account, ticket, balance, rate))
        if anchor.digest(_state(db)) != successor:
            raise ValueError('inconsistent reservation')
        anchor.publish(current, successor)
    # SQLite COMMIT succeeded. No guest or cancellation reply before fsync.
    anchor.publish(successor, successor)
    return True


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
