"""Socket activation for Form lanes on Linux. Accept only a prebound AF_UNIX
SOCK_SEQPACKET listener on fd 0. The service manager owns the socket name,
access checks and listener backlog. No user-space request queue or automatic
respawn: losing a worker fails the pool closed until a supervised restart.
"""
import argparse
import os
from pathlib import Path
import selectors
import signal
import socket
import subprocess
import sys
import time

MAX_WORKERS = 8
ENDPOINT = Path(__file__).with_name('endpoint.py')


def check_listener(listener):
    if (listener.family != socket.AF_UNIX or listener.type != socket.SOCK_SEQPACKET
            or not listener.getsockopt(socket.SOL_SOCKET, socket.SO_ACCEPTCONN)):
        raise ValueError('expected a listening local sequenced-packet socket')


def run(listener, root, slots, requests=None, stopping=lambda: False):
    """At most `slots` live ingress processes. The optional finite request count
    supports controlled draining for batch supervisors and regression tests.
    """
    check_listener(listener)
    if not 1 <= slots <= MAX_WORKERS or requests is not None and requests < 1:
        raise ValueError('invalid worker or request count')
    listener.setblocking(False)
    live = {}
    accepted = 0
    with selectors.DefaultSelector() as events:
        listening = False
        try:
            while not stopping():
                more = requests is None or accepted < requests
                if not more and not live:
                    return
                ready = more and len(live) < slots
                if ready != listening:
                    if ready:
                        events.register(listener, selectors.EVENT_READ)
                    else:
                        events.unregister(listener)
                    listening = ready
                for key, _ in events.select(0.25):
                    if stopping():
                        break
                    if key.fileobj is listener:
                        try:
                            peer, _ = listener.accept()
                        except BlockingIOError:
                            continue
                        with peer:
                            proc = subprocess.Popen([sys.executable, ENDPOINT, root], stdin=peer,
                                                    stdout=subprocess.DEVNULL, close_fds=True)
                        try:
                            fd = os.pidfd_open(proc.pid)
                        except BaseException:
                            proc.kill()
                            proc.wait()
                            raise
                        live[fd] = proc, time.monotonic() + 50
                        events.register(fd, selectors.EVENT_READ)
                        accepted += 1
                    else:
                        proc, _ = live.pop(key.fd)
                        events.unregister(key.fd)
                        os.close(key.fd)
                        if proc.wait():
                            raise RuntimeError('ingress worker failed')
                if any(time.monotonic() >= end for _, end in live.values()):
                    raise TimeoutError('ingress exceeded 50-second deadline')
        finally:
            # Never signal process groups: the independent guardians must keep
            # their locks until all checkers, VMs and adopted helpers exit.
            for fd, (proc, _) in live.items():
                proc.kill()
                proc.wait()
                os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('accounts', type=Path)
    parser.add_argument('--workers', type=int, default=1, choices=range(1, MAX_WORKERS+1))
    parser.add_argument('--requests', type=int)
    args = parser.parse_args()
    # A graceful stop kills only the ingress workers, leaving guardians alive.
    stopped = False
    def stop(*_):
        nonlocal stopped
        stopped = True
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    with socket.socket(fileno=0) as listener:
        run(listener, args.accounts, args.workers, args.requests, lambda: stopped)


if __name__ == '__main__':
    main()
