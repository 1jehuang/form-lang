"""Forced SSH command for one account. sshd passes the account bound to the key.

The client chooses nothing: its command must be the fixed worker name, and the
endpoint comes from the key's own forced command. One connection holds the
account's lease. Losing it closes that worker's input and never replays a call.
"""
import os, select, signal, socket, sys

if os.environ.get('SSH_ORIGINAL_COMMAND') != 'jcode-sandbox-worker-v1':
    sys.exit(126)
lease = socket.socket(socket.AF_UNIX)
lease.connect(sys.argv[1])
_, fds, _, _ = socket.recv_fds(lease, 1, 2)
if len(fds) != 2:
    sys.exit(75)  # The account already has a live connection, or has no worker.
send, take = fds
for s in signal.SIGHUP, signal.SIGTERM:
    signal.signal(s, lambda *_: os._exit(1))


def put(fd, data):
    while data:
        data = data[os.write(fd, data):]


ends = {0: send, take: 1}
while take in ends:
    for fd in select.select(list(ends), [], [])[0]:
        data = os.read(fd, 16384)
        if data:
            put(ends[fd], data)
        else:
            out = ends.pop(fd)
            if fd == 0:
                os.close(out)
