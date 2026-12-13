"""Linux invocation guardian. Only paired.bounded launches this private helper.

Keep the inherited lane flock open until even adopted grandchildren are gone.
The trusted supervisor must spare this process when killing the ingress host.
"""
import ctypes
import os
from pathlib import Path
import select
import signal
import socket
import subprocess
import sys
import time


# -I omits the script directory. Import only from this trusted installation.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory import Refused, admit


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


def supervise(host, capture, timeout, image_fd, abort_fd, vm, command):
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
    deadline = time.monotonic() + timeout
    fds = () if image_fd < 0 else (image_fd,)
    control = None
    if vm:
        control, child = socket.socketpair()
        fds += (child.fileno(),)
        kvm = command[command.index('-accel') + 1] == 'kvm,kernel-irqchip=off'
        command += ['-S', '-chardev', f'socket,id=gate,fd={child.fileno()}',
                    '-mon', 'chardev=gate,mode=control']
    # close_fds keeps the lock, host pidfd and status pipe out of the payload.
    proc = subprocess.Popen(command, start_new_session=True, stdin=subprocess.DEVNULL,
                            stdout=capture, stderr=subprocess.DEVNULL, close_fds=True,
                            pass_fds=fds)
    try:
        if control is not None:
            child.close()
        leader = os.pidfd_open(proc.pid)
        try:
            watch.register(leader, select.POLLIN)
            events = None
            if control is not None:
                try:
                    events = admit(control, watch, deadline, kvm)
                except (Refused, ValueError, OSError, KeyError, TypeError, AttributeError):
                    events = {'refused': True}
            if events is None:
                events = dict(watch.poll(max(0, int((deadline - time.monotonic()) * 1000))))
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
        if control is not None:
            control.close()
    if host not in events:
        if 'refused' in events:
            print('refused')
        elif abort_fd in events:
            print('aborted')
        else:
            print(proc.returncode if leader in events else 'timeout')


if __name__ == '__main__':
    supervise(*map(int, sys.argv[1:7]), sys.argv[7:])
