"""Linux socket activation: serve.py PRIVATE_ACCOUNTS UID [UID ...].

The trusted supervisor supplies an exclusive, prebound AF_UNIX/SOCK_SEQPACKET
listener on fd 0, a finite backlog, access controls and aggregate limits. Use
stable, distinct, non-recycled tenant UIDs, never delegate connected sockets,
and protect the service UID, paths and non-rollback anchors as in anchor.py.
Only the connecting credential can select a provisioned UID.db. No bind,
provisioning, automatic restart or alternate execution path here.

At most 32 accepted clients, with floor(32 / slot count) per UID. Select at
most one ready record per slot per turn. The 2 s selection timeout includes
queueing and is checked between batches. Replies are best effort.

Send one endpoint.py record (ASCII JSON, at most 1024 bytes), keeping the
write side open. An extra record or EOF observed at the pre-submit check
rejects the request. After that boundary abandonment can lose the reply but
never interrupts a shared batch, refunds a charge or authorizes replay. Use
an initial {"epoch":n,"cancel":true} to revoke an unused epoch. Session owns
durable replay checks and guest reply correlation. SIGTERM, SIGINT or 50 min
stops admission, finishes the current batch and drops unsubmitted clients.
There is no timing isolation or fairness guarantee for the external backlog.
"""
import argparse
from contextlib import suppress
import json
from pathlib import Path
import select
import signal
import socket
import time

from service import Session  # Also establishes the trusted serverless imports.
from anchor import check_private
from endpoint import MAX_RECORD, REJECT, account, translate
from supervisor import check_listener

MAX_PEERS = 32
PEER_TIMEOUT = 2
DRAIN_AFTER = 50 * 60  # Includes boot, well inside the guardian's 3600 s lease.


def _send(peer, reply):
    # One nonblocking, atomic seqpacket send. Never wait or retry on a peer.
    data = json.dumps(reply, separators=(',', ':')).encode('ascii')
    with suppress(OSError):
        peer.send(data)


def _accept(listener, root, slots, pending):
    # Reserve capacity for every slot. Even a continuous stream of refusals
    # must yield to already accepted clients after a bounded number of tries.
    limit = MAX_PEERS // len(slots)
    for _ in range(MAX_PEERS - len(pending)):
        try:
            peer, _ = listener.accept()
        except BlockingIOError:
            break
        except ConnectionAbortedError:
            continue
        try:
            peer.setblocking(False)
            slot = slots.get(account(root, peer))
            if slot is None or sum(i == slot for i, _ in pending.values()) >= limit:
                with suppress(OSError):
                    peer.recvmsg(MAX_RECORD, 0)
                    _send(peer, REJECT)
                continue
            pending[peer] = slot, time.monotonic() + PEER_TIMEOUT
        finally:
            if peer not in pending:
                peer.close()


def _read(peer):
    # With zero ancillary space Linux discards rights instead of installing
    # file descriptors. Reject both payload and control-message truncation.
    data, _, flags, _ = peer.recvmsg(MAX_RECORD, 0)
    if flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC):
        raise ValueError('truncated record')
    request = translate(data)
    if set(request) not in ({'epoch', 'input', 'program'}, {'epoch', 'cancel'}):
        raise ValueError('unknown fields')
    return request  # Session checks exact types, values, epoch and fuel.


def _abandoned(peer):
    try:
        peer.recv(1)  # Any second packet (even empty), or EOF.
    except BlockingIOError:
        return False
    except OSError:
        pass
    return True


def _valid(reply, cancel):
    if type(reply) is not dict:
        return False
    if set(reply) == {'status'}:
        return reply['status'] in ('rejected', 'cancelled' if cancel else 'invalid')
    return (not cancel and set(reply) == {'status', 'value'} and reply['status'] == 'result'
            and type(reply['value']) is int and 0 <= reply['value'] <= 255)


def _turn(pending, session, stopping):
    # In acceptance order, take at most one ready record per slot. Idle
    # clients do not hold up later clients, including those of the same UID.
    requests, peers = {}, {}
    for peer, (slot, expires) in list(pending.items()):
        if time.monotonic() < expires:
            if slot in requests:
                continue
            try:
                requests[slot] = _read(peer)
            except BlockingIOError:
                continue
            except (ValueError, RecursionError):
                _send(peer, REJECT)
            except OSError:
                pass  # A peer error, never a Session failure.
            else:
                peers[slot] = peer
                continue
        del pending[peer]
        peer.close()

    for slot, peer in list(peers.items()):
        if _abandoned(peer):
            _send(peer, REJECT)
            del requests[slot], peers[slot], pending[peer]
            peer.close()
    if not requests or stopping():
        return

    replies = session.submit(requests)
    # Validate the whole batch before exposing even the first result. Never
    # forward diagnostics, guest state, unexpected slots or stale reply tags.
    if (type(replies) is not dict or replies.keys() != peers.keys() or
            any(type(i) is not int or not _valid(reply, 'cancel' in requests[i])
                for i, reply in replies.items())):
        raise RuntimeError('invalid resident replies')
    for slot, peer in peers.items():
        if not _abandoned(peer):
            _send(peer, replies[slot])
        del pending[peer]
        peer.close()


def run(listener, root, uids, stopping=lambda: False):
    check_listener(listener)
    check_private(root, directory=True)
    overflow = int(Path('/proc/sys/kernel/overflowuid').read_text())
    if (not 1 <= len(uids) <= 16 or len(set(uids)) != len(uids) or
            any(type(uid) is not int or not 0 <= uid < 0xffffffff or uid == overflow
                for uid in uids)):
        raise ValueError('expected 1 to 16 distinct tenant UIDs')
    paths = [root / f'{uid}.db' for uid in uids]
    slots = {path: i for i, path in enumerate(paths)}
    listener.setblocking(False)
    end = time.monotonic() + DRAIN_AFTER

    def done():
        return stopping() or time.monotonic() >= end

    pending = {}
    with Session(paths) as session:
        try:
            while not done():
                # Poll is only a wakeup. Scan the bounded set in stable order
                # rather than depending on descriptor numbers or event order.
                watch = select.poll()
                if len(pending) < MAX_PEERS:
                    watch.register(listener, select.POLLIN)
                wake = min(end, time.monotonic() + .25)
                for peer, (_, expires) in pending.items():
                    watch.register(peer, select.POLLIN)
                    wake = min(wake, expires)
                watch.poll(max(0, wake - time.monotonic()) * 1000)
                if done():
                    break
                _accept(listener, root, slots, pending)
                _turn(pending, session, done)
        finally:
            for peer in pending:
                peer.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('accounts', type=Path)
    parser.add_argument('uids', type=int, nargs='+')
    args = parser.parse_args()
    stopped = False

    def stop(*_):
        nonlocal stopped
        stopped = True

    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    with socket.socket(fileno=0) as listener:
        run(listener, args.accounts, args.uids, lambda: stopped)


if __name__ == '__main__':
    try:
        main()
    except Exception:
        # Fail closed. Do not print account paths, requests or VM diagnostics.
        raise SystemExit('resident service stopped') from None
