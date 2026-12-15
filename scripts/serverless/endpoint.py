"""One accepted Linux AF_UNIX SOCK_SEQPACKET connection per worker.

The trusted supervisor supplies a connected socket on stdin, never a client
path or a UID in the packet. No listener or provisioning is performed here.
Use a dedicated service UID, a private account directory, and bounded worker
count. A connected socket is a capability: never transfer it between tenants.
"""
import argparse
import json
import os
from pathlib import Path
import socket
import sqlite3
import stat
import struct
import subprocess

from ingress import invoke, unique
from paired import InvocationAborted, abort_socket

MAX_RECORD = 1024
REJECT = {'status': 'rejected'}
ERROR = {'status': 'execution_error'}


def private(path, kind):
    info = path.lstat()
    return (kind(info.st_mode) and info.st_uid == os.geteuid()
            and info.st_mode & 0o077 == 0)


def account(root, peer):
    if peer.family != socket.AF_UNIX or peer.type != socket.SOCK_SEQPACKET:
        raise ValueError('expected local sequenced socket')
    cred = struct.Struct('iII')
    pid, uid, _ = cred.unpack(peer.getsockopt(socket.SOL_SOCKET, socket.SO_PEERCRED, cred.size))
    # Unmapped namespace UIDs can collapse onto a single overflow ID.
    overflow = int(Path('/proc/sys/kernel/overflowuid').read_text())
    if pid <= 0 or uid in (overflow, 0xffffffff) or not private(root, stat.S_ISDIR):
        return None
    lane = root / f'{uid}.db'
    try:
        if private(lane, stat.S_ISREG) and lane.stat().st_nlink == 1:
            return lane
    except FileNotFoundError:
        pass
    return None


def translate(packet):
    return translate_request(json.loads(packet.decode('ascii'), object_pairs_hook=unique))


def translate_request(req):
    """Expand a structured request to guest operations, never a host result."""
    if type(req) is not dict:
        raise ValueError('not an object')
    if set(req) == {'epoch', 'hamming'}:
        pair = req['hamming']
        if (type(pair) is not list or len(pair) != 2
                or any(type(x) is not str or len(x) > 62 or len(x) % 2
                       or any(c not in '0123456789abcdefABCDEF' for c in x) for x in pair)
                or len(pair[0]) != len(pair[1])):
            raise ValueError('expected two equal-length hex strings of at most 31 bytes')
        # Emit one instruction per bit, irrespective of its value. The guest
        # accumulates the distance, never a caller-supplied host count.
        a, b = map(bytes.fromhex, pair)
        ops = bytes(((x ^ y) >> bit) & 1 for x, y in zip(a, b, strict=True) for bit in range(8))
        return {'epoch': req['epoch'], 'input': 0, 'program': ops.hex()}
    if set(req) == {'epoch', 'bitset'}:
        bits = req['bitset']
        if type(bits) is not str or len(bits) >= 256 or set(bits) - {'0', '1'}:
            raise ValueError('invalid bitset')
        # The VM counts set bits. Do not count them on behalf of the guest.
        return {'epoch': req['epoch'], 'input': 0,
                'program': bytes(ord(b) - 48 for b in bits).hex()}
    return req  # existing strict epoch, cancel and program checks in invoke


def handle(root, peer):
    peer.settimeout(2)
    path = account(root, peer)
    # One record, never silently truncate. With no control buffer Linux
    # discards SCM_RIGHTS rather than installing descriptors in this worker.
    data, _, flags, _ = peer.recvmsg(MAX_RECORD, 0)
    if path is None or flags & (socket.MSG_TRUNC | socket.MSG_CTRUNC):
        reply = REJECT
    else:
        try:
            request = translate(data)
        except (ValueError, RecursionError):
            reply = REJECT
        else:
            token = abort_socket.set(peer)
            try:
                reply = invoke(path, request)
            except InvocationAborted:
                # Second packet or write-side close abandons this reservation.
                # The guardian has reaped the child tree before reporting it.
                reply = {'status': 'cancelled'}
            except (OSError, RuntimeError, subprocess.SubprocessError, sqlite3.Error):
                reply = ERROR
            finally:
                abort_socket.reset(token)
    encoded = json.dumps(reply, separators=(',', ':')).encode('ascii')
    if peer.send(encoded) != len(encoded):
        raise RuntimeError('incomplete reply')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('accounts', type=Path)
    args = parser.parse_args()
    with socket.socket(fileno=0) as connection:
        try:
            handle(args.accounts, connection)
        except (TimeoutError, BrokenPipeError, ConnectionResetError):
            # A closed or idle client must not take down the entire pool.
            pass
