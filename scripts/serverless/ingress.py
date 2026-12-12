"""Serialized private stdin adapter. Run under a trusted per-tenant supervisor.

One protected account file per lane. No caller-selected identity, shared
socket, host code compilation, or automatic recovery of missing state.
Reservations are durable before execution: a crash may lose a response but
cannot authorize replay from the same account. Trusted storage must exclude
rollback and concurrent replacement of the database.
"""
import argparse
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from contextlib import closing

from paired import boot, ROOT

IMAGE = ROOT / '.lake/serverless/paired.elf'
MAX = (1 << 64) - 1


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
    uri = path.resolve().as_uri() + '?mode=rw'
    with closing(sqlite3.connect(uri, uri=True)) as db, db:
        db.execute('PRAGMA synchronous=FULL')
        db.execute('BEGIN IMMEDIATE')
        current, fuel = map(int, db.execute('SELECT epoch, fuel FROM lane WHERE id=1').fetchone())
        if epoch != current or len(program) > fuel:
            return {'status': 'rejected'}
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
    while line := stream.readline(1025):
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
