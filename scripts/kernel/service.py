"""Durable, single-writer resident service for trusted local supervisors.

Pass already provisioned account paths, never client-selected paths or UIDs.
One lock and one initial account snapshot per lane span the entire VM. The
protected anchor must be independent of account restores. After a crash the
next session starts from those *durable* balances, not a guest checkpoint.
"""
from contextlib import ExitStack, closing
import fcntl
import json
from pathlib import Path
import sqlite3
import struct
import sys

import machine  # Establish the trusted scripts/serverless import root.
from anchor import Anchor, check_private
from endpoint import translate_request
from ingress import MAX, _reserve, _state, unique


def _open(stack, path):
    anchor = Anchor(path)
    lock = stack.enter_context(anchor.lock.open('rb'))
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    check_private(path)
    with closing(sqlite3.connect(path.resolve().as_uri() + '?mode=rw', uri=True)) as db:
        state = _state(db)
        anchor.recover(anchor.digest(state))
        _, ticket, balance, _ = state
        epoch, fuel = int(ticket), int(balance)
        if not (0 <= epoch <= MAX and 0 <= fuel <= MAX and
                str(epoch) == ticket and str(fuel) == balance):
            raise ValueError('invalid account state')
    return lock.fileno(), anchor, (epoch, fuel)


def _packet(req):
    # Socket requests may already be expanded. An ordinary bytecode job
    # passes through unchanged. A malformed job rejects just this slot.
    try:
        req = translate_request(req)
    except ValueError:
        return None
    epoch = req.get('epoch')
    if type(epoch) is not int or not 0 <= epoch < MAX:
        return None
    if set(req) == {'epoch', 'cancel'} and req['cancel'] is True:
        return struct.pack('<QBBH', epoch, 1, 0, 0)
    if set(req) != {'epoch', 'input', 'program'}:
        return None
    x, code = req['input'], req['program']
    if (type(x) is not int or not 0 <= x <= 255 or type(code) is not str or
            len(code) > 512 or len(code) % 2 or any(c not in '0123456789abcdefABCDEF' for c in code)):
        return None
    payload = bytes.fromhex(code)
    return struct.pack('<QBBH', epoch, 0, x, len(payload)) + payload


class Session:
    """Each submit accepts at most one request per authenticated owner.

    A batch is not atomic across owners. Account reservations may survive
    without replies. An uncertain execution stops the session permanently.
    """
    def __init__(self, paths):
        self.paths = tuple(Path(path) for path in paths)
        if not 1 <= len(self.paths) <= 16:
            raise ValueError('expected 1 to 16 accounts')
        self.stack = None
        self.live = False

    def __enter__(self):
        if self.stack is not None:
            raise RuntimeError('a Session can only be entered once')
        with ExitStack() as stack:
            opened = [_open(stack, path) for path in self.paths]
            self.anchors = [anchor for _, anchor, _ in opened]
            self.accounts = {i: account for i, (_, _, account) in enumerate(opened)}
            locks = tuple(fd for fd, _, _ in opened)
            self.vm = stack.enter_context(machine.boot(self.accounts, locks))
            self.stack = stack.pop_all()
            self.live = True
        return self

    def __exit__(self, *exc):
        if not self.live:
            # Never turn a caught reservation or protocol error into a
            # clean drain. The guardian will terminate the uncertain VM.
            self.vm.ready = False
        self.live = False
        return self.stack.__exit__(*exc)

    def submit(self, requests):
        if not self.live:
            raise RuntimeError('resident service is not active')
        if type(requests) is not dict or not requests or any(
                type(i) is not int or i not in self.accounts for i in requests):
            raise ValueError('batch contains an unknown or missing owner')
        self.live = False
        replies, packets, expected = {}, {}, {}
        for i, req in requests.items():
            packet = _packet(req)
            if packet is None:
                replies[i] = {'status': 'rejected'}
                continue
            epoch, cancel, _, cost = struct.unpack_from('<QBBH', packet)
            # This is the existing ingress transaction, including token bucket,
            # anchor recovery, COMMIT and settled-anchor fsync. No packet is
            # sent until every accepted debit in this batch is durable.
            if not _reserve(self.paths[i], self.anchors[i], epoch, cost):
                replies[i] = {'status': 'rejected'}
                continue
            old, fuel = self.accounts[i]
            if old != epoch or fuel < cost:
                raise RuntimeError('unexpected change to a locked account')
            packets[i] = packet
            expected[i] = (epoch + 1, fuel - cost, cancel)
        if packets:
            for i, (tag, value, epoch, fuel) in self.vm.batch(packets).items():
                if tag == 0 or (epoch, fuel, int(tag == 1)) != expected[i]:
                    raise RuntimeError('guest disagrees with durable reservation')
                self.accounts[i] = (epoch, fuel)
                replies[i] = ({'status': 'result', 'value': value} if tag == 3 else
                              {'status': 'cancelled' if tag == 1 else 'invalid'})
        if replies.keys() != requests.keys():
            raise RuntimeError('incomplete resident batch')
        self.live = True
        return replies


def run(paths, stream):
    """Trusted batch CLI. Positional lane order comes only from the supervisor.
    Untrusted callers must use the credential-bound socket adapter instead.
    """
    with Session(paths) as session:
        while line := stream.readline(16385):
            if len(line) > 16384 or not line.endswith(b'\n'):
                raise ValueError('oversize or partial batch')
            row = json.loads(line.decode('ascii'), object_pairs_hook=unique)
            if not isinstance(row, list) or len(row) != len(paths):
                raise ValueError('expected one array cell per account')
            active = {i: req for i, req in enumerate(row) if req is not None}
            replies = session.submit(active) if active else {}
            print(json.dumps([replies.get(i) for i in range(len(paths))]), flush=True)


if __name__ == '__main__':
    run(sys.argv[1:], sys.stdin.buffer)
