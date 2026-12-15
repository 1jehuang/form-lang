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
import tcg_inventory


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

# Zero byte fuel does not preclude an empty program. This reaches the full
# ten-call bound, including the four embedded calls. The count field is hex.
ALL_SIX = MAX_CASES[:2] + tuple(
    (packet(epoch, value, b''), RESULT, value)
    for epoch, value in enumerate((0, 255, 17, 42), start=2)
)
EXTRA = packet(4, 17, b'\x01')
TRAILING = struct.pack('<H', len(EXTRA)) + EXTRA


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
            return got
        if not chunk or not expected.startswith(got):
            raise ValueError(f'expected {expected!r}, received {got!r}')


def exchange(send, receive, scenario):
    receive(b'MAIL\n')
    if scenario == 'partial':
        send(b'\x0c\x00\x00')
        return
    if scenario in ('oversize', 'wipe fault', 'failure timeout'):
        send(struct.pack('<H', 269))
        return
    cases = {
        'maximum': MAX_CASES,
        'wrong last ack': MAX_CASES,
        'all-six': ALL_SIX,
    }.get(scenario, CASES)
    for index, (payload, tag, value) in enumerate(cases):
        frame = struct.pack('<H', len(payload)) + payload
        send(frame)
        ticket = len(cases) - index - 1
        receive(bytes((tag, value, ticket)))
        if scenario == 'missing ack' or (scenario == 'missing last ack' and ticket == 0):
            return
        if ((scenario == 'stale ack' and index == 1) or
                (scenario == 'wrong last ack' and ticket == 0)):
            # Replay the previous ticket: 5 on reply two, 1 on reply six.
            send(bytes((ticket + 1,)))
            return
        ack = bytes((ticket,))
        if scenario == 'trailing' and ticket == 0:
            # Queue another complete frame with the final echo. No seventh
            # reply may precede the exact receipt or follow it before EOF.
            ack += TRAILING
        send(ack)


def boot(elf, scenario):
    deadline = time.monotonic() + BOOT_SECONDS
    argv = tcg_inventory.check_argv(isolation.command(elf), elf)
    with subprocess.Popen(argv, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, bufsize=0) as guest:
        sent, seen = bytearray(), bytearray()

        def send(data):
            if guest.stdin.write(data) != len(data):
                raise OSError('short serial write')
            sent.extend(data)

        def receive(expected):
            seen.extend(expect(guest.stdout, expected, deadline))

        try:
            # All requests and acks together fit in a single pipe buffer.
            os.set_blocking(guest.stdin.fileno(), False)
            if scenario != 'before greeting':
                exchange(send, receive, scenario)
            if scenario == 'wipe fault':
                receipt, status = b'', 37
            elif scenario in ('success timeout', 'failure timeout'):
                receipt, status = b'', 35
            elif scenario == 'maximum':
                receipt, status = b'0000000000000006 FORM BOOT DONE\n', 33
            elif scenario == 'all-six':
                receipt, status = b'000000000000000a FORM BOOT DONE\n', 33
            elif scenario not in ('normal', 'trailing'):
                receipt, status = b'FORM BOOT FAIL\n', 35
            else:
                receipt, status = b'0000000000000007 FORM BOOT DONE\n', 33
            receive(receipt)
            receive(b'')
            actual = guest.wait(timeout=remaining(deadline))
            if actual != status:
                raise ValueError(f'expected QEMU status {status}, received {actual}')
            return sent, seen
        finally:
            if guest.poll() is None:
                guest.kill()  # Popen context reaps on every exit path.


def compare(elf):
    # Keep the independent per-turn expectations above. Also hand the bytes
    # actually written/read to Lean, without any reply or call-count hints.
    root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        for label in ('normal', 'maximum', 'all-six', 'trailing', 'stale ack',
                      'oversize', 'partial', 'missing ack', 'missing last ack', 'wrong last ack'):
            try:
                sent, seen = boot(elf, label)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                raise SystemExit(f'{label} boot: {exc}') from exc
            (Path(tmp) / f'{label}.in').write_bytes(sent)
            (Path(tmp) / f'{label}.out').write_bytes(seen)
        (Path(tmp) / 'suffix').write_bytes(TRAILING)
        subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/proof-witness/PilotCapture.lean', tmp],
                       cwd=root, check=True, timeout=60)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('usage: serial_pilot.py pilot.elf')
    # Separate paused instance, before any firmware runs. No monitor is
    # attached to the regression boots, which use stdio for COM1 instead.
    tcg_inventory.check_inventory(isolation.command(sys.argv[1]), sys.argv[1])
    print('PASS: paused pilot TCG profile, 1 CPU, 32 MiB and expected devices.')
    compare(sys.argv[1])
    print('PASS: six UART exchanges, seven ring-3 calls. Six protocol failure boots halted.')
    print('PASS: queued seventh request produced no additional reply or guest call.')
    print('PASS: six maximum frames, fuel exhaustion and two cancellations, six ring-3 calls.')
    print('PASS: two full programs then four empty ones at zero fuel, ten ring-3 calls.')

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
