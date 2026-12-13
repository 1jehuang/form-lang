"""Boot two bounded bytecode invocations, never arbitrary native payloads."""
from argparse import ArgumentParser
from contextvars import ContextVar
from pathlib import Path
import os
import fcntl
import struct
import sys
import subprocess
from contextlib import ExitStack

from isolation import command

ROOT = Path(__file__).resolve().parents[2]
# Scoped to the synchronous invocation, including wrapped boot callbacks.
lane_lock = ContextVar('lane_lock', default=None)
# Only the already authenticated connection may abort its own current job.
abort_socket = ContextVar('abort_socket', default=None)


class InvocationAborted(RuntimeError):
    pass


def encode(arg, program, gas):
    if not (0 <= arg < 256 and 0 <= gas <= 256 and len(program) <= 256):
        raise ValueError('invalid invocation bounds')
    return struct.pack('<259Q', arg, len(program), gas, *program.ljust(256, b'\0'))


def bounded(argv, timeout, directory, *, vm=False, image_fd=-1):
    """Keep launcher input private and bound diagnostics and descendants."""
    limits = ['prlimit', '--core=0', '--fsize=65536', '--nofile=128',
              '--cpu=' + str(timeout)]
    if vm:
        limits.append('--as=2147483648')
    with ExitStack() as stack:
        # VM and checker output may contain private receipts. Keep the data in
        # an anonymous memory file too, not a host filesystem temporary file.
        capture = stack.enter_context(os.fdopen(os.memfd_create(
            'form-receipts', os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING), 'w+b'))
        host = os.pidfd_open(os.getpid())
        stack.callback(os.close, host)
        lock = lane_lock.get()
        shared = (host, capture.fileno()) + (() if lock is None else (lock.fileno(),))
        if image_fd >= 0:
            shared += (image_fd,)
        peer = abort_socket.get()
        abort_fd = -1
        if peer is not None:
            # The activation socket is often stdin; the guardian closes stdin.
            abort_fd = os.dup(peer.fileno())
            stack.callback(os.close, abort_fd)
            shared += (abort_fd,)
        command = [*limits, '--', *argv]
        # A separate session survives host group termination. Never kill the
        # guardian on timeout: it owns the deadline and the final waitpid.
        with subprocess.Popen([sys.executable, '-I', Path(__file__).with_name('guard.py'),
                               str(host), str(capture.fileno()), str(timeout), str(image_fd),
                               str(abort_fd), str(int(vm and image_fd >= 0)), *command],
                              cwd=ROOT, start_new_session=True, pass_fds=shared,
                              stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL) as guard:
            report = guard.stdout.read().strip()
            if guard.wait() or not report:
                raise RuntimeError('invocation guardian failed')
        if report == b'refused':
            raise RuntimeError('prelaunch inventory rejected')
        if report == b'aborted':
            raise InvocationAborted()
        if report == b'timeout':
            raise subprocess.TimeoutExpired(command, timeout)
        status = int(report)
        fcntl.fcntl(capture, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW |
                    fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL)
        capture.seek(0)
        out = capture.read(4097)
        if len(out) > 4096:
            raise RuntimeError('oversized guest or checker output')
        return status, out


def boot(image, first, second):
    # Patch only the two fixed-size private data slots. They are initialized
    # RAM inside the ELF, never assembler source or executable machine code.
    # No named ELF survives a host crash. Seal before either consumer gets a
    # descriptor so the VM cannot observe bytes different from the checker.
    with os.fdopen(os.memfd_create('form-jobs', os.MFD_ALLOW_SEALING | os.MFD_CLOEXEC), 'wb') as fd:
        # Never parse or execute an unpinned ELF. The checker also locks the
        # loader envelope to the two file offsets below. The private copy is
        # the exact snapshot booted, not a second read of the caller's path.
        with image.open('rb') as src:
            blob = bytearray(src.read(105837))
        for off, job in [(0x8000, first), (0x12000, second)]:
            blob[off:off + 259 * 8] = encode(*job)
        fd.write(blob)
        fd.flush()
        fcntl.fcntl(fd, fcntl.F_ADD_SEALS, fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW |
                    fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL)
        elf = f'/proc/self/fd/{fd.fileno()}'
        # Authenticated ingress holds this context throughout the reservation.
        # Do not infer the policy from the candidate's own header fields.
        mode = '--service-wire' if lane_lock.get() is not None else '--wire'
        status, expected = bounded([sys.executable, 'scripts/kpages/check.py', mode, elf], 30, None,
                            image_fd=fd.fileno())
        if status != 0:
            raise RuntimeError('image rejected')
        status, output = bounded(command(elf), 10, None, vm=True, image_fd=fd.fileno())
        return receipts(status, output, expected)


def receipts(status, output, expected):
    """Accept exactly two canonical supervisor frames and the completion marker.

    The VM, not the predictor, supplies each return value. Do not allow Python
    numeric syntax, whitespace folding or alternative line separators on wire.
    """
    if status != 33 or len(output) != 2 * 52 + len(b'FORM BOOT DONE\n'):
        raise RuntimeError('incomplete guest execution')
    results = []
    canonical = bytearray()
    for index in range(2):
        offset = 52 * index
        # All but the final two value digits and final status digit are fixed.
        flag = output[offset + 32] - ord('0')
        try:
            value = int(output[offset + 48:offset + 50], 16)
        except ValueError as error:
            raise RuntimeError('malformed guest response') from error
        if flag not in (0, 1) or not 0 <= value <= 255 or (not flag and value):
            raise RuntimeError('bad response')
        slot = 0x201000 + 4096 * index
        canonical.extend(f'{slot:016x} {flag:016x} {value:016x} \n'.encode('ascii'))
        results.append(value if flag else None)
    canonical.extend(b'FORM BOOT DONE\n')
    if canonical != output:
        raise RuntimeError('noncanonical guest response')
    if output != expected:
        raise RuntimeError('guest receipt disagrees with the admitted image')
    return results


def checks(image):
    fixed = (255, b'\x01\x01', 2)
    for job, want in [((0, b'\x02', 1), 255), ((55, b'', 0), 55),
                      ((66, b'\xff', 1), None), ((77, b'\x01', 0), None),
                      ((120, bytes([1])*256, 256), 120)]:
        for pair, expected in [((fixed,job), [1,want]), ((job,fixed), [want,1])]:
            got = boot(image, *pair)
            if got != expected:
                raise RuntimeError(f'got {got}, expected {expected}')
    print('PASS: 10 paired ring3 boots, 20 invocations with reset and independent results')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--image', type=Path, default=ROOT / '.lake/serverless/paired.elf')
    p.add_argument('--check', action='store_true')
    p.add_argument('jobs', nargs='*', help='two input:gas:hex-program tuples')
    args = p.parse_args()
    if args.check:
        checks(args.image)
    else:
        if len(args.jobs) != 2:
            p.error('pass exactly two jobs')
        def job(text):
            value, gas, code = text.split(':')
            if len(code) > 512:
                p.error('program too long')
            return int(value), bytes.fromhex(code), int(gas)
        print(boot(args.image, *(job(text) for text in args.jobs)))
