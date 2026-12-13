"""Linux invocation guardian. Only paired.bounded launches this private helper.

Keep the inherited lane flock open until even adopted grandchildren are gone.
The trusted supervisor must spare this process when killing the ingress host.
"""
import ctypes
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import time


def drain(children):
    # The checker runs Lake and Lean. Even a helper that changed sessions or
    # forked during killpg becomes our child as its ancestors die. Only signal
    # direct children, whose PIDs cannot be recycled until we wait for them.
    while True:
        try:
            if os.waitpid(-1, os.WNOHANG)[0]:
                continue
        except ChildProcessError:
            return
        for pid in children.read_text().split():
            try:
                os.kill(int(pid), signal.SIGKILL)
            except ProcessLookupError:
                pass
        time.sleep(0.005)


def supervise(host, capture, timeout, image_fd, abort_fd, command):
    children = Path(f'/proc/self/task/{os.getpid()}/children')
    children.read_bytes()  # Fail before spawn if procfs lacks child enumeration.
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    libc = ctypes.CDLL(None, use_errno=True)
    PR_SET_CHILD_SUBREAPER = 36
    if libc.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), 'cannot become subreaper')
    watch = select.poll()
    watch.register(host, select.POLLIN)
    # The host opened its own pidfd *before* spawn. No getppid/arming race.
    if abort_fd >= 0:
        watch.register(abort_fd, select.POLLIN)
    initial = dict(watch.poll(0))
    if host in initial:
        return
    if abort_fd in initial:
        print('aborted')
        return
    # close_fds keeps the lock, host pidfd and status pipe out of the payload.
    proc = subprocess.Popen(command, start_new_session=True, stdin=subprocess.DEVNULL,
                            stdout=capture, stderr=subprocess.DEVNULL, close_fds=True,
                            pass_fds=(() if image_fd < 0 else (image_fd,)))
    try:
        leader = os.pidfd_open(proc.pid)
        try:
            watch.register(leader, select.POLLIN)
            events = dict(watch.poll(timeout * 1000))
        finally:
            os.close(leader)
    finally:
        # Don't reap the leader until after killpg: its PID pins the group ID.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        drain(children)
    if host not in events:
        if abort_fd in events:
            print('aborted')
        else:
            print(proc.returncode if leader in events else 'timeout')


if __name__ == '__main__':
    supervise(*map(int, sys.argv[1:6]), sys.argv[6:])
