"""Offline TCG pilot: exercise one trusted UART channel after the embedded cases."""

import os
from pathlib import Path
import select
import struct
import subprocess
import sys
import time
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'serverless'))
import isolation


REJECTED, CANCELLED, INVALID, RESULT = range(4)  # native/mailbox.h
BOOT_SECONDS = 15


def packet(epoch, value, code, cancel=False):
    # KService.Wire.encode: owner comes from the channel, not the serial data.
    return struct.pack('<QBBH', epoch, cancel, value, len(code)) + code


# Fresh account: epoch 0, fuel 512. Only the three invocations spend fuel.
INC = packet(0, 41, b'\x01')
CASES = (
    (INC, RESULT, 42),
    (INC, REJECTED, 0),
    (packet(1, 41, b'\x01')[:-1], REJECTED, 0),  # truncate only the inner frame
    (packet(1, 0, b'\xff'), INVALID, 0),
    (packet(2, 0, b'\x02'), RESULT, 255),
    (packet(3, 0, b'', cancel=True), CANCELLED, 0),
)

# Two full programs exhaust fuel. Cancellation still advances the epoch.
FULL = b'\x01' * 256
MAX_CASES = (
    (packet(0, 41, FULL), RESULT, 41),
    (packet(1, 41, FULL), RESULT, 41),
    (packet(2, 41, FULL), REJECTED, 0),
    (packet(2, 41, FULL, cancel=True), CANCELLED, 0),
    (packet(2, 41, FULL), REJECTED, 0),
    (packet(3, 41, FULL, cancel=True), CANCELLED, 0),
)


def remaining(deadline):
    seconds = deadline - time.monotonic()
    if seconds <= 0:
        raise TimeoutError('pilot boot deadline exceeded')
    return seconds


def expect(stream, expected, deadline):
    # Empty expectation checks EOF, including any bytes after the receipt.
    got = b''
    while True:
        if not select.select([stream], [], [], remaining(deadline))[0]:
            raise TimeoutError(f'waiting for {expected!r}, received {got!r}')
        chunk = os.read(stream.fileno(), len(expected) - len(got) or 1)
        got += chunk
        if got == expected:
            return
        if not chunk or not expected.startswith(got):
            raise ValueError(f'expected {expected!r}, received {got!r}')


def exchange(guest, deadline, scenario):
    expect(guest.stdout, b'MAIL\n', deadline)
    if scenario == 'partial':
        if guest.stdin.write(b'\x0c\x00\x00') != 3:
            raise OSError('short partial-frame write')
        return
    if scenario in ('oversize', 'wipe fault', 'failure timeout'):
        if guest.stdin.write(struct.pack('<H', 269)) != 2:
            raise OSError('short serial length write')
        return
    cases = MAX_CASES if scenario == 'maximum' else CASES
    for index, (payload, tag, value) in enumerate(cases):
        frame = struct.pack('<H', len(payload)) + payload
        if guest.stdin.write(frame) != len(frame):
            raise OSError('short serial request write')
        ticket = len(cases) - index - 1
        expect(guest.stdout, bytes((tag, value, ticket)), deadline)
        if scenario == 'missing ack':
            return
        # On the negative boot, replay the first ack on the second reply.
        replay = scenario == 'stale ack' and index == 1
        ack = bytes((5 if replay else ticket,))
        if scenario == 'trailing' and ticket == 0:
            # Queue another complete frame with the final echo. No seventh
            # reply may precede the exact receipt or follow it before EOF.
            extra = packet(4, 17, b'\x01')
            ack += struct.pack('<H', len(extra)) + extra
        if guest.stdin.write(ack) != len(ack):
            raise OSError('short serial ack write')
        if replay:
            break


def boot(elf, scenario):
    deadline = time.monotonic() + BOOT_SECONDS
    with subprocess.Popen(isolation.command(elf), stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, bufsize=0) as guest:
        try:
            # All requests and acks together fit in a single pipe buffer.
            os.set_blocking(guest.stdin.fileno(), False)
            if scenario != 'before greeting':
                exchange(guest, deadline, scenario)
            if scenario == 'wipe fault':
                receipt, status = b'', 37
            elif scenario in ('success timeout', 'failure timeout'):
                receipt, status = b'', 35
            elif scenario == 'maximum':
                receipt, status = b'0000000000000006 FORM BOOT DONE\n', 33
            elif scenario not in ('normal', 'trailing'):
                receipt, status = b'FORM BOOT FAIL\n', 35
            else:
                receipt, status = b'0000000000000007 FORM BOOT DONE\n', 33
            expect(guest.stdout, receipt, deadline)
            expect(guest.stdout, b'', deadline)
            actual = guest.wait(timeout=remaining(deadline))
            if actual != status:
                raise ValueError(f'expected QEMU status {status}, received {actual}')
        finally:
            if guest.poll() is None:
                guest.kill()  # Popen context reaps on every exit path.


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: serial_pilot.py pilot.elf')
    for label in ('normal', 'maximum', 'trailing', 'stale ack', 'oversize', 'partial', 'missing ack'):
        try:
            boot(sys.argv[1], label)
        except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
            raise SystemExit(f'{label} boot: {exc}') from exc
    print('PASS: six UART exchanges, seven ring-3 calls. Four protocol failure boots halted.')
    print('PASS: queued seventh request produced no additional reply or guest call.')
    print('PASS: six maximum frames, fuel exhaustion and two cancellations, six ring-3 calls.')

    # Build negative fixtures separately, never change the normal pilot.
    original = Path(sys.argv[1]).read_bytes()
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        # Require an impossible return value or call count at each guard.
        # The first two must stop before MAIL, the third after all replies.
        for offset, expected in ((0x13dc, 1), (0x13eb, 4), (0x13f9, 1)):
            image = bytearray(original)
            if image[offset] != expected:
                raise SystemExit('unexpected controller guard operand')
            image[offset] = expected + 1
            fixture = Path(tmp) / f'guard-{offset:x}.elf'
            fixture.write_bytes(image)
            boot(fixture, 'after replies' if offset == 0x13f9 else 'before greeting')
        print('PASS: two guard failures before MAIL and one after all replies.')
        # Skip one STOSQ range while retaining both scans. Initialized job
        # words make either omission observable before the failure receipt.
        for offset, count in ((0x1800a, 3072), (0x18017, 5824)):
            image = bytearray(original)
            if image[offset-1:offset+4] != struct.pack('<BI', 0xb9, count):
                raise SystemExit('unexpected terminal erase count')
            struct.pack_into('<I', image, offset, 0)
            fixture = Path(tmp) / f'skip-{offset:x}.elf'
            fixture.write_bytes(image)
            boot(fixture, 'wipe fault')
        # Keep IN and the full retry count, but mask the transmitter-ready
        # bit out of TEST. Neither diagnostic may print or exit successfully.
        image = bytearray(original)
        if image[0x164b:0x164e] != bytes((0xec, 0xa8, 0x20)):
            raise SystemExit('unexpected console line-status test')
        image[0x164d] = 0
        fixture = Path(tmp) / 'never-ready.elf'
        fixture.write_bytes(image)
        for label in ('success timeout', 'failure timeout'):
            boot(fixture, label)
    print('PASS: both stalled terminal diagnostics exited silently with status 35.')
    print('PASS: both omitted erase ranges stopped before receipt with readback status 37.')
