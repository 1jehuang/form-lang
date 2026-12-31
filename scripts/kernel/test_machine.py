"""Guarded regression. Compare the live UART including ACKs with Oracle.lean
and independent owner-order, balance, tag and bytecode computations."""
import argparse
from contextlib import nullcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import statistics
import struct
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

import machine
from guest_admission import request_tail
from test_service import Accounts


class Capture:
    """Observe only bytes actually exchanged at the socket."""
    def __init__(self, uart):
        self.sock = uart
        self.sent = bytearray()
        self.received = bytearray()

    @property
    def sizes(self):
        return len(self.sent), len(self.received)

    def invoice(self):
        """Price a completed public test session, not the predictor's inputs."""
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            a, b = Path(tmp) / 'to-guest', Path(tmp) / 'from-guest'
            a.write_bytes(self.sent)
            b.write_bytes(self.received)
            cmd = ['lake', 'env', 'lean', '--run', 'scripts/kernel/Invoice.lean', a, b]
            out = subprocess.check_output(cmd, cwd=machine.ROOT, stderr=subprocess.PIPE, timeout=45)
            return tuple(map(int, out.split()))

    def settimeout(self, timeout):
        self.sock.settimeout(timeout)

    def sendall(self, data):
        self.sock.sendall(data)
        self.sent.extend(data)

    def recv(self, n):
        data = self.sock.recv(n)
        self.received.extend(data)
        return data


def call(epoch, code=b'', arg=0, flag=0):
    return struct.pack('<QBBH', epoch, flag, arg, len(code)) + code


def expect(account, packet):
    epoch, fuel = account
    denied = 0, 0, epoch, fuel
    if len(packet) < 12:
        return denied
    ticket, cancel, value, length = struct.unpack_from('<QBBH', packet)
    if length != len(packet) - 12 or cancel > 1 or ticket != epoch or epoch == machine.MAX:
        return denied
    if cancel:
        return 1, 0, epoch + 1, fuel
    if length > fuel:
        return denied
    code = packet[12:]
    if any(x > 2 for x in code):
        return 2, 0, epoch + 1, fuel - length
    return 3, (value + code.count(1) - code.count(2)) % 256, epoch + 1, fuel - length


def initial(ledger):
    return {owner: (epoch, fuel, None) for owner, (epoch, fuel) in ledger.items()}


def review_for(ledger):
    """Check raw fixture predictions against a private round-robin ledger."""
    balances = initial(ledger)
    cursor = 15

    def review(data, predicted):
        nonlocal cursor
        if len(data) < 2:
            raise ValueError('missing batch mask')
        mask, = struct.unpack_from('<H', data)
        offset = 2
        expected = {}
        for owner in range(16):
            if not mask & (1 << owner):
                continue
            if owner not in balances or offset + 2 > len(data):
                raise ValueError('unknown owner or missing packet length')
            size, = struct.unpack_from('<H', data, offset)
            offset += 2
            if size > 268 or offset + size > len(data):
                raise ValueError('invalid outer packet length')
            expected[owner] = expect(balances[owner][:2], data[offset:offset + size])
            offset += size
        if not mask or offset != len(data):
            raise ValueError('empty batch or trailing bytes')
        order = sorted(expected, key=lambda i: (i-cursor-1) % 16)
        if list(predicted) != order or predicted != expected:
            raise AssertionError(f'predicted {predicted}, expected {expected} in order {order}')
        rows = {}
        for owner, (tag, _, epoch, fuel) in expected.items():
            bucket = balances[owner][2]
            if tag:
                stamp = 0 if bucket is None else bucket[0] + 10**9
                bucket = (stamp, 7 * 10**9)
            rows[owner] = (epoch, fuel, bucket)
        balances.update(rows)
        cursor = order[-1]
        return data, rows

    return review


class Guest(unittest.TestCase):
    def test_identity_and_seals(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'copy.elf'
            data = machine.IMAGE.read_bytes()
            for other in (data[:-1], data + b'!', data[:-1] + bytes([data[-1] ^ 1])):
                path.write_bytes(other)
                with self.assertRaisesRegex(RuntimeError, 'witness'):
                    machine.sealed(path)
            path.write_bytes(data)
            fd = machine.sealed(path)
            try:
                path.write_bytes(b'changed after sealing')
                self.assertEqual(os.pread(fd, len(data), 0), data)
                self.assertEqual(fcntl.fcntl(fd, fcntl.F_GET_SEALS),
                                 fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW |
                                 fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL)
                with self.assertRaises(PermissionError):
                    os.write(fd, b'x')
            finally:
                os.close(fd)

    def test_stopped_inventory(self):
        cmd = machine.command

        def changed(image):
            argv = cmd(image)
            argv[argv.index('-m') + 1] = '48M'
            return argv

        with patch.object(machine, 'command', changed), self.assertRaises(machine.GuestExit) as error:
            with machine.guest(()) as uart:
                machine._end(uart, time.monotonic() + machine.TIMEOUT)
        self.assertEqual(error.exception.status, b'refused\n')

    def test_serial_refusals(self):
        header = struct.pack('<QHQQ', 93, 1, 0, 10)
        for case in ('nonce', 'enabled', 'owner', 'size', 'session', 'number', 'lane'):
            with self.subTest(case=case):
                with self.assertRaises(machine.GuestExit) as error, machine.guest(()) as uart:
                    end = time.monotonic() + machine.TIMEOUT
                    self.assertEqual(machine._receive(uart, 7, end), b'FORM16\n')
                    if case == 'nonce':
                        machine._send(uart, bytes(8), end)
                    elif case == 'enabled':
                        machine._send(uart, header[:8] + bytes(2), end)
                    else:
                        machine._send(uart, header, end)
                        self.assertEqual(machine._receive(uart, 13, end), b'READY' + header[:8])
                        if case == 'owner':
                            machine._send(uart, b'\x02\0', end)
                        elif case == 'size':
                            machine._send(uart, struct.pack('<HH', 1, 269), end)
                        else:
                            machine._send(uart, struct.pack('<HH', 1, 12) + call(0), end)
                            raw = machine._receive(uart, 35, end)
                            self.assertEqual(machine.RECORD.unpack(raw), (93, 1, 0, 3, 0, 1, 10))
                            k = {'session': 8, 'number': 16, 'lane': 17}[case]
                            machine._send(uart, raw[:k-1] + bytes([raw[k-1] ^ 1]), end)
                    machine._end(uart, end)
                self.assertEqual(error.exception.status, b'35\n')

    def test_serial_partial_timeouts(self):
        header = struct.pack('<QHQQ', 93, 1, 0, 10)
        packet = call(0, b'\x01\x02')
        frame = struct.pack('<HH', 1, len(packet)) + packet
        cases = [('header', k) for k in (0, 7, 8, 9, 10, 17, 18, 25)]
        # Waiting for the first mask byte is idle, not a partial delivery.
        cases.extend([('mask', 1), ('length', 3), ('payload', len(frame) - 1)])
        for case, k in cases:
            with self.subTest(case=case, k=k):
                with self.assertRaises(machine.GuestExit) as error, machine.guest(()) as uart:
                    end = time.monotonic() + machine.TIMEOUT
                    self.assertEqual(machine._receive(uart, 7, end), b'FORM16\n')
                    if case == 'header':
                        if k:
                            machine._send(uart, header[:k], end)
                    else:
                        machine._send(uart, header, end)
                        self.assertEqual(machine._receive(uart, 13, end), b'READY' + header[:8])
                        machine._send(uart, frame[:k], end)
                    machine._end(uart, end)  # Keep input open until guest EOF.
                self.assertEqual(error.exception.status, b'35\n')

    def test_second_batch_ack_refusal(self):
        header = struct.pack('<QH', 93, 7) + struct.pack('<QQ', 0, 10) * 3

        def framed(epoch, arg):
            packet = call(epoch, b'\x01', arg)
            return struct.pack('<H', len(packet)) + packet

        # Owner 1 moves the cursor so the next turn must publish 2, 0, 1.
        first = struct.pack('<H', 2) + framed(0, 10)
        second = struct.pack('<H', 7) + framed(0, 20) + framed(1, 30) + framed(0, 40)
        cases = [('session', 8), ('number', 16), ('lane', 17)]
        cases.extend(('idle', k) for k in (0, 7, 8, 15, 16))
        pairs = []
        for case, k in cases:
            with self.subTest(case=case, k=k):
                with self.assertRaises(machine.GuestExit) as error, machine.guest(()) as sock:
                    uart = Capture(sock)
                    end = time.monotonic() + machine.TIMEOUT
                    self.assertEqual(machine._receive(uart, 7, end), b'FORM16\n')
                    machine._send(uart, header, end)
                    self.assertEqual(machine._receive(uart, 13, end), b'READY' + header[:8])
                    machine._send(uart, first, end)
                    raw = machine._receive(uart, machine.RECORD.size, end)
                    self.assertEqual(machine.RECORD.unpack(raw), (93, 1, 1, 3, 11, 1, 9))
                    records = raw
                    machine._send(uart, raw[:17], end)
                    self.assertEqual(machine._receive(uart, 12, end), b'NEXT' + struct.pack('<Q', 1))
                    machine._send(uart, second, end)
                    intake = uart.sent.copy()
                    raw = machine._receive(uart, machine.RECORD.size, end)
                    records += raw
                    self.assertEqual(machine.RECORD.unpack(raw), (93, 2, 2, 3, 41, 1, 9))
                    machine._send(uart, raw[:17], end)
                    raw = machine._receive(uart, machine.RECORD.size, end)
                    self.assertEqual(machine.RECORD.unpack(raw), (93, 3, 0, 3, 21, 1, 9))
                    records += raw
                    if case == 'idle':
                        # Leave the UART open and silent after the correct prefix.
                        if k:
                            machine._send(uart, raw[:k], end)
                    else:
                        machine._send(uart, raw[:k-1] + bytes([raw[k-1] ^ 1]), end)
                    machine._end(uart, end)  # EOF before owner 1, NEXT or DONE.
                self.assertEqual(error.exception.status, b'35\n')

                pairs.append((uart.sent, records))
                if len(pairs) == 1:
                    # RX cuts before any second response. A complete intake
                    # projects owner 2 even without evidence of delivery.
                    n = machine.RECORD.size
                    pairs.extend([(intake, records[:2*n]), (intake[:-1], records[:n])])

        self.assertEqual(len(pairs), len(cases) + 2)
        self.check_charges(pairs, mutate=True)

    def check_charges(self, pairs, *, mutate=False):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            cmd = ['lake', 'env', 'lean', '--run', 'scripts/kernel/Charges.lean']
            for i, (rx, expected) in enumerate(pairs):
                a, b = Path(tmp) / f'rx-{i}', Path(tmp) / f'records-{i}'
                a.write_bytes(rx)
                b.write_bytes(expected)
                cmd.extend([a, b])
            proc = subprocess.run(cmd, cwd=machine.ROOT, capture_output=True, timeout=45)
            self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)

            if not mutate:
                return
            altered = bytearray(pairs[-1][1])
            altered[-1] ^= 1
            cmd[-1].write_bytes(altered)
            proc = subprocess.run(cmd, cwd=machine.ROOT, capture_output=True, timeout=45)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn(b'projected record mismatch', proc.stderr + proc.stdout)

    def test_bad_outer_after_next(self):
        header = struct.pack('<QH', 93, 7) + struct.pack('<QQ', 0, 10) * 3
        packet = call(0, b'\x01', 10)
        first = struct.pack('<HH', 1, len(packet)) + packet
        # Lane 0 uses its new epoch. Reject lane 1 before publishing either reply.
        packet = call(1, b'\x02', 20)
        staged = struct.pack('<HH', 3, len(packet)) + packet
        disabled = struct.pack('<H', 0x8001)
        cases = [('size 269', staged + struct.pack('<H', 269)),
                 ('size 65535', staged + struct.pack('<H', 65535)),
                 ('disabled', disabled), ('high byte timeout', disabled[:1])]
        for case, second in cases:
            with self.subTest(case=case):
                with self.assertRaises(machine.GuestExit) as error, machine.guest(()) as uart:
                    end = time.monotonic() + machine.TIMEOUT
                    self.assertEqual(machine._receive(uart, 7, end), b'FORM16\n')
                    machine._send(uart, header, end)
                    self.assertEqual(machine._receive(uart, 13, end), b'READY' + header[:8])
                    machine._send(uart, first, end)
                    raw = machine._receive(uart, machine.RECORD.size, end)
                    self.assertEqual(machine.RECORD.unpack(raw), (93, 1, 0, 3, 11, 1, 9))
                    machine._send(uart, raw[:17], end)
                    self.assertEqual(machine._receive(uart, 12, end), b'NEXT' + struct.pack('<Q', 1))
                    machine._send(uart, second, end)
                    machine._end(uart, end)  # Leave input open. No reply or marker before EOF.
                self.assertEqual(error.exception.status, b'35\n')

    def test_predictor_refuses_partial_body(self):
        header = struct.pack('<QHQQ', 1, 1, 0, 1)

        def framed(data):
            return struct.pack('<H', len(data)) + data

        book = framed(struct.pack('<QQB', 0, 1, 0))
        ready = framed(header) + book
        for message, n in [(b'\x01', 0), (framed(header)[:-1], 0), (framed(header+b'!') + book, 0),
                           (struct.pack('<H', 267), 0), (ready + struct.pack('<H', 4323), 20),
                           (ready + framed(b'\0\0\0'), 20),
                           (ready + framed(b'\x01\0\x01\0'), 20)]:
            out = subprocess.run([machine.CHECKER], capture_output=True, input=message, timeout=10,
                                 env=os.environ | {'LEAN_NUM_THREADS': '1'})
            self.assertNotEqual(out.returncode, 0)
            self.assertEqual(out.stdout, (b'FORM16\nREADY'+header[:8])[:n])

    def test_joint_peak(self):
        # ServiceResident.joint_peak, with the live nonce. Last byte invalid,
        # but all 256 bytes must be charged to each of the 16 accounts.
        ledger = {i: (0, 256) for i in range(16)}
        packets = {i: call(0, b'\x02'*255 + b'\xff', 255) for i in ledger}
        with machine.guest(()) as uart, machine.predictor() as model:
            log = Capture(uart)
            vm = machine.Machine(log, model, initial(ledger), review_for(ledger))
            start = len(log.sent), len(log.received)
            replies = vm.batch(packets)
            self.assertEqual(list(replies), list(range(16)))
            self.assertEqual(replies, {i: (2, 0, 1, 0) for i in ledger})
            self.assertEqual((len(log.sent)-start[0], len(log.received)-start[1]), (4594, 572))
            vm.finish()
        self.assertEqual(log.sizes, (4862, 604))
        self.assertEqual(log.invoice(), (886, 20688, 66016, 184608, 48))
        # The last ACK's slot byte immediately precedes the stop mask.
        for stream, index in [(log.sent, -3), (log.received, -1)]:
            stream[index] ^= 1
            with self.assertRaises(subprocess.CalledProcessError) as error:
                log.invoice()
            stream[index] ^= 1
            self.assertEqual(error.exception.stdout, b'')
            self.assertIn(b'invalid resident transcript or reply', error.exception.stderr)

    def test_live_capture(self):
        ledger = {i: (0, 65536) for i in range(16)}
        ledger[1] = (machine.MAX - 1, machine.MAX)
        ledger[2] = (0, 0)
        rng = random.Random(827)
        with machine.guest(()) as uart, machine.predictor() as model:
            log = Capture(uart)
            vm = machine.Machine(log, model, initial(ledger), review_for(ledger))
            cursor, count, rounds = 15, 0, 0
            tags = set()
            records = bytearray()

            def exercise(packets):
                nonlocal cursor, count, rounds
                before = len(log.received)
                replies = vm.batch(packets)
                # One record per decision, then the 12-byte NEXT marker.
                records.extend(log.received[before:before + machine.RECORD.size * len(replies)])
                order = sorted(packets, key=lambda i: (i-cursor-1) % 16)
                self.assertEqual(list(replies), order)
                for i, reply in replies.items():
                    self.assertEqual(reply, expect(ledger[i], packets[i]))
                    tags.add(reply[0])
                    ledger[i] = reply[2:]
                cursor = order[-1]
                rounds += 1
                count += len(replies)
                self.assertEqual(vm.count, count)

            exercise({7: call(0, b'\x01', 255)})
            first_ack = len(log.sent) - 17
            time.sleep(.05)
            exercise({i: call(ledger[i][0], b'\x02'*256, i) for i in reversed(ledger)})
            exercise({7: call(0), 1: call(machine.MAX), 2: call(0, b'\xff', flag=1),
                      4: b'', 12: call(1, flag=2), 13: call(1)+b'\x00', 15: call(1, b'\xff')})
            for _ in range(96):
                packets = {}
                for i in rng.sample(range(16), rng.randint(1, 16)):
                    epoch, _ = ledger[i]
                    code = bytes(rng.randrange(3) for _ in range(rng.choice([0, 1, 3, 31, 255])))
                    arg = rng.randrange(256)
                    packets[i] = rng.choice([call(epoch, code, arg), call(epoch, code, arg),
                                              call(epoch, code+b'\xff', arg), call(epoch, flag=1),
                                              call(epoch ^ 1), rng.randbytes(rng.randrange(269))])
                exercise(packets)
            vm.finish()
        self.assertEqual(tags, {0, 1, 2, 3})
        self.check_charges([(log.sent, records)])
        self.assertEqual(len(log.received), 32 + 35*count + 12*rounds)
        self.assertEqual(log.received[-12:], b'DONE' + struct.pack('<Q', count))
        with tempfile.TemporaryDirectory() as tmp:
            a, b = Path(tmp) / 'in', Path(tmp) / 'out'
            cmd = ['lake', 'env', 'lean', '--run', 'scripts/kernel/Oracle.lean', a, b]

            def compare(tx, rx, error=None):
                a.write_bytes(tx)
                b.write_bytes(rx)
                proc = subprocess.run(cmd, cwd=machine.ROOT, capture_output=True, timeout=45)
                if error is None:
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                else:
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(error, proc.stderr + proc.stdout)

            compare(log.sent, log.received)
            bad = log.sent.copy()
            bad[first_ack+16] ^= 1
            compare(bad, log.received, b'invalid resident transcript')
            compare(log.sent[:-1], log.received, b'invalid resident transcript')
            compare(log.sent, log.received + b'!', b'mismatch at byte')
            compare(log.sent, log.received[:-1], b'mismatch at byte')
            altered = log.received.copy()
            altered[20+18] ^= 1
            compare(log.sent, altered, b'mismatch at byte 38')
        print(f'{rounds} live rounds, {count} checked replies, {len(log.sent)} RX and '
              f'{len(log.received)} TX bytes, RX ledger, full Oracle replay and 5 controls', flush=True)


class FormKernel(unittest.TestCase):
    backend = '--tcg'
    artifacts = machine.ROOT / '.lake/serverless'
    banner = b'Form Kernel: x86_64\n'

    def execute(self, *args, timeout=45):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as cwd:
            return subprocess.run(args, cwd=cwd, stdin=subprocess.DEVNULL,
                                  capture_output=True, timeout=timeout)

    def guest(self, *args, memory=128, output=b'', status=0):
        result = self.execute(self.artifacts / 'form-kernel', self.backend, '--report', '--memory',
                              str(memory), *args)
        expected = self.banner + output + f'\nForm Kernel: exit {status:#x} \n'.encode()
        self.assertEqual((result.returncode, result.stdout), (status, expected), result.stderr)

    def test_static(self):
        for name, label in [('Probe', 'PROBE'), ('Threads', 'THREADS'),
                            ('SignalProbe', 'SIGNAL'), ('SweepProbe', 'SWEEP'),
                            ('ReserveProbe', 'RESERVE'),
                            ('StorageProbe', 'STORAGE'),
                            ('ClockProbe', 'CLOCK'),
                            ('AlarmProbe', 'ALARM'),
                            ('CpuTimerProbe', 'CPUTIMER'),
                            ('SessionProbe', 'SESSION'),
                            ('ByteLockProbe', 'LOCK'),
                            ('PacketProbe', 'PACKET'),
                            ('LoopProbe', 'LOOP'),
                            ('MoveProbe', 'MOVE'),
                            ('ReturnProbe', 'RETURN'),
                            ('GuardProbe', 'GUARD'),
                            ('PolicyProbe', 'POLICY'),
                            ('RouteProbe', 'ROUTE'),
                            ('SelectProbe', 'SELECT'),
                            ('WordProbe', 'WORD'),
                            ('LeafProbe', 'LEAF'),
                            ('RollbackProbe', 'ROLLBACK'),
                            ('CloseProbe', 'CLOSE'),
                            ('AccountProbe', 'ACCOUNT'),
                            ('DemandProbe', 'DEMAND'),
                            ('RunProbe', 'RUN'),
                            ('FaultProbe', 'FAULT'),
                            ('PrivateProbe', 'PRIVATE'),
                            ('EofProbe', 'EOF')]:
            with self.subTest(name=name):
                path = self.artifacts / name
                native = self.execute(path)
                self.assertEqual(native.returncode, 0, native.stderr)
                self.assertEqual(native.stdout, f'FORM {label} PASS\n'.encode())
                args = ('legacy',) if name == 'ReturnProbe' else ()
                expected = native.stdout
                if name == 'RouteProbe':
                    # Do not issue unsupported or tagged syscall numbers on the host.
                    args, expected = ('guest',), b'FORM CALLS PASS\n'
                self.guest('--file', '/probe', path, '--', '/probe', *args, output=expected)

    def test_path_descriptor(self):
        # The probe creates a symlink and must never run natively.
        probe = self.artifacts / 'PathProbe'
        self.guest('--file', '/probe', probe, '--file', '/path-fixture/item', probe, '--', '/probe')

    def test_console(self):
        # Opens /dev/console. Only ever pass this probe as opaque guest data.
        probe = self.artifacts / 'ConsoleProbe'
        result = subprocess.run([self.artifacts / 'form-kernel', self.backend, '--memory', '128',
                                 '--stdin', '--file', '/probe', probe, '--', '/probe'],
                                input=b'AB', capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, b'FORM CONSOLE PASS', b''))

    def test_page_proof(self):
        """Neither stale ownership nor a wrong merge may replace the checked Pages frame."""
        compiler = machine.ROOT / 'form'
        kernel = machine.ROOT / 'scripts/kernel'
        # Even a single system root now validates the full supervisor peer set.
        host_timeout = 600
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            frame = Path(tmp) / 'frame'
            subprocess.run([compiler, '--proof-frame', kernel / 'Pages.form', frame],
                           cwd=tmp, capture_output=True, check=True, timeout=host_timeout)
            expected = frame.read_bytes()
            self.assertTrue(expected)

            src = Path(tmp) / 'src'
            src.mkdir()
            for source in kernel.glob('*.form'):
                shutil.copyfile(source, src / source.name)
            mutations = (
                ('Leaves', 'pgPublishedFields', b'filetag = Pte_file_mask & prior;',
                 b'filetag = Pte_borrow_mask & prior;'),
                ('Leaves', 'pgJoinedRights', b'merged = perms | old;', b'merged = perms & old;'),
                # Claim that joining W (row 2) and X (column 4) produces just W.
                ('LeafGuard', 'LeafPairCases', b'k2 k3 k2 k3 k6 k7', b'k2 k3 k2 k3 k2 k7'),
            )
            script = '/form --proof-frame /src/Pages.form frame >&2\n'
            guest_errors = []
            for module, name, old, new in mutations:
                source = (src / f'{module}.form').read_bytes()
                self.assertEqual(source.count(old), 1)
                bad = src / f'{name}.form'
                bad.write_bytes(source.replace(old, new))
                result = subprocess.run([compiler, '--proof-frame', bad, frame], cwd=tmp,
                                        capture_output=True, timeout=host_timeout)
                self.assertEqual(result.returncode, 1)
                # These direct leaf checks point at the named theorem's
                # header, unlike the generated architecture obligations.
                line, = (i for i, row in enumerate(source.splitlines(), 1)
                         if row.startswith(f'theorem {name} '.encode()))
                error = f'{line}: declaration {name} failed type checking\n'
                self.assertEqual(result.stderr, f'{bad}:{error}'.encode())
                guest_errors.append(f'/src/{bad.name}:{error}'.encode())
                self.assertTrue(frame.read_bytes() == expected, 'host Pages frame clobbered')
                script += f'if /form --proof-frame /src/{bad.name} frame >&2; then exit 1; fi\n'
            script += '/usr/bin/cat frame\n'
            # Include the full peer replay under software emulation. Keep
            # the short watchdog checks in test_rejections independent.
            seconds = 3400 if self.backend == '--tcg' else 660
            result = self.execute(self.artifacts / 'form-kernel', self.backend, '--memory', '1024',
                                  '--ticks', str(100 * seconds), '--wall-ms', str(1000 * seconds),
                                  '--file', '/form', compiler, '--tree', '/src', src,
                                  '--elf', '/usr/bin/cat', '/usr/bin/cat', '--elf', '/bin/sh', '/bin/sh',
                                  '--', '/bin/sh', '-ec', script, timeout=seconds + 10)
            self.assertEqual(result.returncode, 0, result.stderr[-500:])
            for error in guest_errors:
                self.assertIn(error, result.stderr)
            self.assertTrue(result.stdout == expected, 'guest Pages frame mismatch')

    def test_binary_channels(self):
        cli = [self.artifacts/'form-kernel', self.backend, '--memory', '128']
        data = bytes((71*i+17) & 255 for i in range(65539))
        err = bytes(range(255, -1, -1))
        cap = len(data) + len(err)
        probe = self.artifacts/'StreamProbe'
        args = ['--file', '/probe', probe, '--', '/probe']
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            def run(command, payload=data):
                return subprocess.run(command, input=payload, cwd=tmp, capture_output=True, timeout=45)

            for command in [[probe], [*cli, '--stdin', '--output-bytes', str(cap), *args]]:
                with self.subTest(runner=command[0]):
                    result = run(command)
                    self.assertEqual(result.returncode, 211, result.stderr[:512])
                    self.assertEqual(result.stdout, data)
                    self.assertEqual(result.stderr, err)
            # Even a byte-for-byte terminal record in fd 1 is just data.
            terminal = b'\x04\x01\x00\xff\nForm Kernel: exit 0x0 \n'
            for options, expected in [([], b''), (['--stdin'], terminal)]:
                r = run([*cli, *options, '--', '/usr/bin/cat'], terminal)
                self.assertEqual((r.returncode, r.stdout, r.stderr), (0, expected, b''))
            r = run([*cli, '--', '/bin/sh', '-c', 'printf X; printf Y >&2; exit 255'], b'')
            self.assertEqual((r.returncode, r.stdout, r.stderr), (255, b'X', b'Y'))
            r = run([*cli, '--stdin', '--output-bytes', str(cap-1), *args])
            self.assertEqual(r.returncode, 126)
            self.assertLessEqual(len(r.stdout), len(data))
            self.assertNotEqual((r.stdout, r.stderr), (data, err))
            r = run([*cli, '--stdin', '--', '/usr/bin/true'], bytes(16777217))
            self.assertEqual((r.returncode, r.stdout), (126, b''))
            # A pipe with a live writer must not leave packing outside the deadline.
            with subprocess.Popen([*cli, '--stdin', '--wall-ms', '150', '--', '/usr/bin/cat'],
                                  cwd=tmp, stdin=subprocess.PIPE, stdout=subprocess.DEVNULL,
                                  stderr=subprocess.DEVNULL) as child:
                try:
                    self.assertEqual(child.wait(timeout=8), 124)
                finally:
                    if child.poll() is None:
                        child.kill()
            for flags in [['--stdin']*2, ['--report']*2, ['--trace']*2,
                          ['--output-bytes', '0'], ['--output-bytes', '1073741825'],
                          ['--output-bytes', 'x'], ['--output-bytes', '1']*2]:
                r = run([*cli, *flags, '--', '/usr/bin/true'], b'')
                self.assertEqual((r.returncode, r.stdout), (1, b''), flags)
                self.assertIn(b'invalid arguments', r.stderr)

    def test_supervisor(self):
        path = self.artifacts/'form-kernel.elf'
        data = bytearray(path.read_bytes())
        def seal(image):
            return subprocess.run([self.artifacts/'seal'], input=image, capture_output=True, timeout=10)
        result = seal(data)
        self.assertEqual(result.returncode, 0, result)
        ro, rw, end = map(int, result.stdout.split())
        self.assertTrue(0x100000 < ro < rw < end <= 0x400000)
        self.assertEqual((ro | rw) % 4096, 0)
        # Keep the program and proof checks independent: these are copies
        # of the final ELF only and are never booted.
        for name, slot, field, word in [('text+w', 1, 24, 7), ('ro+x', 2, 24, 5),
                                        ('data+x', 3, 24, 7), ('alias', 3, 12, ro),
                                        ('overlap', 1, 20, rw), ('bss', 3, 20, 0x400000)]:
            with self.subTest(name=name):
                bad = data.copy()
                struct.pack_into('<I', bad, 52 + 32*slot + field, word)
                result = seal(bad)
                self.assertEqual((result.returncode, result.stdout), (1, b''))

        # No alternate AP targets if an opcode drifts within the RX region.
        for point in (0x4cc, 0x4d0, 0x5b2, 0x5b6, 0x5ba, 0x5be, 0x5c3, 0x5c8,
                      0x5ce, 0x5d3, 0x5e1, 0x5e5, 0x667, 0x66a):
            with self.subTest(site=point):
                bad = data.copy()
                bad[4096 + point] ^= 1
                result = seal(bad)
                self.assertEqual((result.returncode, result.stdout), (1, b''))

    def test_interpreters(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            outer, inner = Path(tmp)/'outer', Path(tmp)/'inner'
            # Preserve one shebang argument including embedded whitespace.
            outer.write_bytes(b'#! ./mid  abc X\n')
            inner.write_bytes(b'#! /usr/bin/echo\t one two\t \n')
            self.guest('--file', '/start', outer, '--file', '/mid', inner,
                       '--elf', '/usr/bin/echo', '/usr/bin/echo', '--', '/start', 'foo',
                       output=b'one two ./mid abc X /start foo\n')
            # execve, not just the initial loader. The interpreter is dynamic.
            outer.write_bytes(b'#!/bin/sh\nprintf "ok:%s/%s/%s\\n" "$0" "$1" "$VAR"\n')
            self.guest('--env', 'VAR=world', '--file', '/start', outer, '--elf', '/bin/sh',
                       '/bin/sh', '--', '/bin/sh', '-c', 'exec /start hello',
                       output=b'ok:/start/hello/world\n')

    def test_dynamic(self):
        self.guest('--', '/usr/bin/echo', 'hello world', output=b'hello world\n')
        self.guest('--', '/usr/bin/false', status=1)

    def test_make(self):
        recipe = ('--eval=build:;@form --assembly /prog.form /tmp/a.s --unverified >/tmp/build.log && '
                  'as -o /tmp/a.o /tmp/a.s >/tmp/build.log && ld -o /tmp/app /tmp/a.o && /tmp/app')
        self.guest('--elf', '/bin/sh', '/bin/sh', '--elf', '/usr/bin/as', '/usr/bin/as',
                   '--elf', '/usr/bin/ld', '/usr/bin/ld', '--file', '/usr/bin/form',
                   machine.ROOT / 'form', '--file', '/prog.form', machine.ROOT / 'scripts/kernel/Probe.form',
                   '--', '/usr/bin/make', recipe, 'build', memory=512, output=b'FORM PROBE PASS\n')

    def test_project(self):
        """Explicit tree inputs are byte snapshots, not host mounts or guest commands."""
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            a, b = root / 'sources', root / 'tools'
            (a / 'src').mkdir(parents=True)
            b.mkdir()
            probe = a / 'src' / 'main unit.form'
            shutil.copyfile(machine.ROOT / 'scripts/kernel/Probe.form', probe)
            original = probe.read_bytes()
            (a / 'empty').write_bytes(b'')
            shutil.copyfile(self.artifacts / 'Probe', b / 'probe')
            trees = ('--tree', '/demo', a, '--tree', '/tools', b)
            self.guest(*trees, '--', '/tools/probe', output=b'FORM PROBE PASS\n')
            recipe = ('--eval=build:;@test -f /demo/empty && test ! -s /demo/empty && form --assembly '
                      '"/demo/src/main unit.form" /tmp/p.s --unverified >/tmp/log && as -o /tmp/p.o /tmp/p.s '
                      '&& ld -o /tmp/p /tmp/p.o && /tmp/p '
                      '&& ! (echo changed >"/demo/src/main unit.form") 2>/dev/null')
            self.guest(*trees, '--elf', '/bin/sh', '/bin/sh', '--elf', '/usr/bin/as', '/usr/bin/as',
                       '--elf', '/usr/bin/ld', '/usr/bin/ld', '--file', '/usr/bin/form', machine.ROOT / 'form',
                       '--', '/usr/bin/make', recipe, 'build', memory=512, output=b'FORM PROBE PASS\n')
            self.assertEqual(probe.read_bytes(), original)
            (root / 'link').symlink_to(a, target_is_directory=True)
            (root / 'none').mkdir()
            (root / 'hidden').mkdir()
            (root / 'hidden/.x').touch()
            (root / 'linked').mkdir()
            (root / 'linked/x').symlink_to(probe)
            (root / 'pipes').mkdir()
            os.mkfifo(root / 'pipes/in')
            for options in [('--tree', '/', a), ('--tree', '/bad/../prefix', a),
                            ('--tree', '/demo', b / 'probe'), ('--tree', '/demo', root / 'none'),
                            ('--tree', '/demo', root / 'hidden'), ('--tree', '/demo', root / 'linked'),
                            ('--tree', '/demo', root / 'link'), ('--tree', '/demo', root / 'pipes'),
                            (*trees, '--file', '/demo/empty', probe), (*trees, '--tree', '/demo', a)]:
                with self.subTest(options=options):
                    result = self.execute(self.artifacts / 'form-kernel', self.backend, *options,
                                          '--', '/usr/bin/echo', 'unexpected')
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n'))

    def test_load_page_join(self):
        image = bytearray((self.artifacts / 'Probe').read_bytes())
        entry, headers = struct.unpack_from('<QQ', image, 24)
        size, count = struct.unpack_from('<HH', image, 54)
        ph = struct.Struct('<II6Q')
        self.assertEqual(size, ph.size)
        end = headers + count * size
        loads = [p for p in range(headers, end, size) if ph.unpack_from(image, p)[0] == 1]
        for pos in loads:
            kind, flags, offset, addr, phys, filesz, memsz, align = ph.unpack_from(image, pos)
            if flags == 5 and addr <= entry < addr + filesz - 1:
                break
        else:
            self.fail('no splittable RX Probe entry')
        self.assertEqual(addr // 4096, (addr + memsz - 1) // 4096)
        # Shift later loads into the spare NOTE slot, preserving order and phnum.
        spare = loads[-1] + size
        self.assertLess(spare, end)
        self.assertEqual(ph.unpack_from(image, spare)[0], 4)
        tail = pos + size
        image[tail + size:spare + size] = image[tail:spare]
        cut = entry - addr + 1  # The second mapping must preserve the entry byte.
        ph.pack_into(image, pos, kind, flags, offset, addr, phys, cut, cut, align)
        ph.pack_into(image, tail, kind, 4, offset + cut, addr + cut, phys + cut,
                     filesz - cut, memsz - cut, align)
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            path = Path(tmp) / 'split'
            args = ('--file', '/probe', path, '--', '/probe')
            path.write_bytes(image)
            self.guest(*args, output=b'FORM PROBE PASS\n')
            struct.pack_into('<I', image, tail + 4, 6)  # R to RW, only the page is WX.
            path.write_bytes(image)
            result = self.execute(self.artifacts / 'form-kernel', self.backend, '--report',
                                  '--memory', '128', *args)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (126, self.banner + b'Form Kernel: executable refused\n', b''))

    def test_rejections(self):
        probe = self.artifacts / 'Probe'
        image = bytearray(probe.read_bytes())
        entry, headers = struct.unpack_from('<QQ', image, 24)
        size, count = struct.unpack_from('<HH', image, 54)
        for pos in range(headers, headers + size * count, size):
            kind, flags, offset, address, _, length = struct.unpack_from('<IIQQQQ', image, pos)
            if kind == 1 and flags == 5 and address <= entry <= address + length - 2:
                break
        else:
            self.fail('no executable Probe entry')
        wx = image.copy()
        struct.pack_into('<I', wx, pos + 4, flags | 2)
        start = offset + entry - address
        image[start:start+2] = b'\xeb\xfe'  # x86 jmp to self, guest only
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            bad = Path(tmp) / 'bad'
            for name, data, options in [
                ('invalid', b'not ELF', []), ('wx', wx, []), ('loop', image, ['--ticks', '10']),
                ('cycle', b'#!/probe\n', []), ('empty', b'#! \t\n', []),
                ('nul', b'#!/probe\0bad\n', []), ('absent', b'#!/missing\n', []),
                ('header', b'#!/' + b'x'*255 + b'\n', []),
                ('wall', image, ['--ticks', '360000', '--wall-ms', '120']),
                ('zero', image, ['--wall-ms', '0']),
                ('huge', image, ['--wall-ms', '3600001']),
                ('twice', image, ['--wall-ms', '1000', '--wall-ms', '120']),
                ('missing', Path('/usr/bin/echo').read_bytes(), []),
                ('duplicate', probe.read_bytes(), ['--file', '/probe', probe]),
                ('wrong', probe.read_bytes(), ['--file', '/../bad', probe]),
            ]:
                with self.subTest(name=name):
                    bad.write_bytes(data)
                    result = self.execute(self.artifacts / 'form-kernel', self.backend, '--report', '--memory', '128',
                                          *options, '--file', '/probe', bad, '--', '/probe')
                    if name == 'wall':
                        self.assertEqual(result.returncode, 124, result)
                        self.assertNotIn(b'tick limit', result.stdout)
                        continue
                    if name in ('duplicate', 'wrong', 'zero', 'huge', 'twice'):
                        expected = (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n')
                    elif name == 'loop':
                        expected = (124, self.banner + b'Form Kernel: tick limit\n', b'')
                    else:
                        expected = (126, self.banner + b'Form Kernel: executable refused\n', b'')
                    self.assertEqual((result.returncode, result.stdout, result.stderr), expected)


class FormDirect(FormKernel):
    """No QEMU or fallback: the same supervisor and ABI on a direct KVM child."""
    backend = '--kvm'

    def test_direct_seal(self):
        # The host must recheck the profile at launch. These aren't guest
        # programs: every image is refused before entering any vCPU.
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            binary = root/'form-kernel'
            binary.write_bytes((self.artifacts/'form-kernel').read_bytes())
            binary.chmod(0o700)
            supervisor = root/'form-kernel.elf'
            image = bytearray((self.artifacts/'form-kernel.elf').read_bytes())
            wx = image.copy()
            struct.pack_into('<I', wx, 52+32+24, 7)
            for bad in [b'', image[:-1], wx]:
                supervisor.write_bytes(bad)
                result = self.execute(binary, '--kvm', '--memory', '128', '--', '/usr/bin/true')
                self.assertEqual((result.returncode, result.stdout), (126, b''), result)
                self.assertIn(b'invalid supervisor', result.stderr)


class FormArchitecture(unittest.TestCase):
    """Host-only checks of the supervisor's required implementation proofs."""

    @classmethod
    def setUpClass(cls):
        cls.healthy_outputs = {}
        cls.addClassCleanup(cls.healthy_outputs.clear)

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def _valid_frame(self, module, mode='--proof-frame'):
        for source in Path(__file__).resolve().parent.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'
        builder = (self.cwd / 'Build.form').read_text()
        suffix = request_tail(profile.read_bytes(), builder)
        self.assertIn('string assembly "--assembly-set"', builder.splitlines())

        def check():
            # Only the test copy is re-pinned. Keep the production dialect
            # and ordered link inventory even when testing a changed source.
            request = '2:' + hashlib.sha256(profile.read_bytes()).hexdigest() + suffix
            return subprocess.run([machine.ROOT / 'form', mode, '--architecture', request,
                                   module + '.form', frame], cwd=self.cwd, capture_output=True, timeout=1200)

        # Each healthy invocation checks every peer. Reuse only the exact
        # root's output for the same mode and inputs, never a rejection.
        inputs = tuple((p.name, hashlib.sha256(p.read_bytes()).digest())
                       for p in sorted(self.cwd.glob('*.form')))
        key = (module, mode, hashlib.sha256((machine.ROOT / 'form').read_bytes()).digest(), inputs)
        # Standalone probes also borrow this method without setUpClass.
        cache = getattr(self, "healthy_outputs", {})
        if key in cache:
            good = cache[key]
            frame.write_bytes(good)
        else:
            frame.unlink(missing_ok=True)
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            cache[key] = good
        return module.encode(), check, frame, good

    def _repinned_refusal(self, baseline):
        module, check, frame, good = baseline
        # Refresh the closure and profile in the private fixture, but never
        # authorize a new mathematical contract during admission.
        stale = check()
        self.assertEqual(stale.returncode, 1)
        digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                              stale.stderr)
        self.assertIsNotNone(digest, stale.stderr)
        self.assertEqual(frame.read_bytes(), good)
        profile = self.cwd / 'Architecture.form'
        prefix = b'module ' + module + b' '
        updated, count = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$', prefix + digest[1],
                                 profile.read_bytes())
        self.assertEqual(count, 1)
        profile.write_bytes(updated)
        rejected = check()
        self.assertEqual(rejected.returncode, 1, rejected.stderr)
        self.assertEqual(frame.read_bytes(), good)
        return rejected.stderr

    def _assert_repinned_rejected(self, baseline, declaration):
        # Standalone probes borrow this assertion, not all of this class.
        self.assertEqual(FormArchitecture._repinned_refusal(self, baseline),
                         b'declaration ' + declaration + b' failed type checking\n')

    def test_architecture_contract_drift(self):
        # Consistently require 8 KiB instead of 4 KiB alignment in the table
        # walk, its plan AND its proof. All declarations still typecheck.
        # Only a separate approval can authorize this change in behavior.
        baseline = self._valid_frame('Rights')
        for name, old, new, count in (
                ('Rights', b'bits = page & 4095', b'bits = page & 8191', 1),
                ('RightsFlow', b'(lit 0xfff)', b'(lit 0x1fff)', 1),
                ('RightsPolicy', b'(lit 0xfff)', b'(lit 0x1fff)', 3)):
            path = self.cwd / (name + '.form')
            raw = path.read_bytes()
            self.assertEqual(raw.count(old), count, name)
            path.write_bytes(raw.replace(old, new))
        error = self._repinned_refusal(baseline)
        match = re.fullmatch(rb'architecture contract differs; computed SHA256: ([0-9a-f]{64})\n', error)
        self.assertIsNotNone(match, error)
        self.assertNotIn(b'contract ' + match[1], (self.cwd / 'Architecture.form').read_bytes())

    def test_live_bar_rights(self):
        # The supervisor walks twice. The only possible absent huge page
        # belongs to the newly attached low BAR, not to an arbitrary gap.
        baseline = self._valid_frame('Rights')
        profile = self.cwd / 'Architecture.form'
        cases = (
            ('rightsAttached', 'want = base + 0x34000', 'want = base + 0x35000'),
            ('rightsAttached', 'want = want + 4096', 'want = want + 8192'),
            ('rightsWindow', 'if base > 0x80000000', 'if base > 0xb4000000'),
            ('rightsWindow', 'x = base + 0x3ff00000', 'x = base + 0xbf00000'),
            ('rightsWindow_tables', 'x = base + 0x40000000', 'x = base + 0xc000000',
             'RightsWindow', '0x40000000)) bad (eq flags (lit 0xd) ok graphics);\n  read64 dir',
             '0xc000000)) bad (eq flags (lit 0xd) ok graphics);\n  read64 dir', 'RightsWindowRequired'),
            ('rightsWindow', 'top = load64 high 32', 'top = load64 high 24'),
            ('rightsWindow', 'if live != 1 goto bad', 'if live != 2 goto bad'),
            ('rightsWindow', 'if top != 0 goto bad', 'if top == 0 goto bad'),
            ('rightsWindow', 'if info == 0 goto absent', 'if info != 0 goto absent'),
            ('rightsWindow', 'bar = load64 info 216', 'bar = load64 info 208'),
            ('rightsWindow', 'x = bar & 16383', 'x = bar & 4095'),
            ('rightsWindow', 'if bar < 0x80000000', 'if bar < 0x40000000'),
            ('rightsWindow', 'if bar >= 0x10000000000', 'if bar >= 0x20000000000'),
            ('rightsWindow', 'if x == 0 goto bad\ntables:', 'if x != 0 goto bad\ntables:'),
            ('rightsWindow_tables', 'if bar >= 0xc0000000', 'if bar >= 0xa0000000'),
            ('rightsWindow_tables', 'frame = bar & 0xffe00000', 'frame = bar & 0xffc00000'),
            ('rightsWindow_tables', 'if frame < x goto bad', 'if frame > x goto bad'),
            ('rightsWindow_tables', 'if p < y goto bad', 'if p > y goto bad'),
            ('rightsWindow_tables', 'stop = pt + 4096', 'stop = pt + 4088'),
            ('rightsWindow_loop', 'if p != pt goto next', 'if p == pt goto next'),
            ('rightsWindow_loop', 'p = p + 16\nnext:', 'p = p + 24\nnext:'),
            ('rightsWindow_loop', 'if p < stop goto loop', 'if p < pt goto loop'),
            ('kRights_walk', 'call rightsWindow high', 'call rightsWindow map'),
            ('kRights_huge', 'if phys == skip goto retired', 'if phys != skip goto retired'),
            ('rightsAttached', 'want = bar | 0x800000000000001b', 'want = bar | 0x800000000000001f',
             'RightsWindow', 'let leaf := bor bar (lit 0x800000000000001b)',
             'let leaf := bor bar (lit 0x800000000000001f)', 'RightsAttachedChecked'),
            ('rightsWindow_tables', 'if x != 1 goto bad\nframe = 0', 'if x != 2 goto bad\nframe = 0',
             'RightsWindow', 'eq v (lit 0x1) (lt bar', 'eq v (lit 0x2) (lt bar', 'RightsWindowRequired'),
            ('kRights_walk', 'if skip == 0xffffffffffffffff', 'if skip == 0xfffffffffffffffe',
             'RightsFlow', 'eq skip (lit 0xffffffffffffffff)', 'eq skip (lit 0xfffffffffffffffe)',
             'RightsAliasChecked'),
            ('kRights_small', 'ptr = map + 16', 'ptr = map + 24',
             'RightsFlow', 'huge next (plus direct (lit 0x10))', 'huge next (plus direct (lit 0x18))',
             'RightsSmallChecked'),
            ('kRights_huge', 'if entry != 0 goto bad\nnextLeaf:', 'if entry != 32 goto bad\nnextLeaf:',
             'RightsFlow', 'eq entry (lit 0x0) advance bad', 'eq entry (lit 0x20) advance bad',
             'RightsHugeChecked'),
            ('kRights_huge', 'phys = phys + 0x200000', 'phys = phys + 0x400000',
             'RightsFlow', 'next := plus phys (lit 0x200000)', 'next := plus phys (lit 0x400000)',
             'RightsHugeChecked'),
        )
        for segment, before, after, *pair in cases:
            for paired in range(2 if pair else 1):
                with self.subTest(guard=before, paired=bool(paired)):
                    edits = [('Rights', before, after)]
                    if paired:
                        edits.append(pair[:3])
                    original = {profile: profile.read_bytes()}
                    try:
                        for module, old, new in edits:
                            path = self.cwd / (module + '.form')
                            raw = original[path] = path.read_bytes()
                            self.assertEqual(raw.count(old.encode()), 1, old)
                            path.write_bytes(raw.replace(old.encode(), new.encode()))
                        claim = pair[3] if paired else 'ArchFlow_' + segment
                        self._assert_repinned_rejected(baseline, claim.encode())
                    finally:
                        for path, raw in original.items():
                            path.write_bytes(raw)
                            self.assertEqual(path.read_bytes(), raw)

    def test_architecture_behavior_laws(self):
        # Change both the procedure and its flow plan, leaving callees intact.
        cases = (
            ('AddressSpace', 'AddressSpaceFlow', 'PageDescent',
             'nextLevel = level - 1', 'nextLevel = level - 2',
             'sat level (lit 0x1)', 'sat level (lit 0x2)'),
            ('Event', 'EventFlow', 'ProbeDepth',
             'if maxout == 0 goto ready', 'if maxout == 1 goto ready',
             'eq capacity z (ret one)', 'eq capacity one (ret one)'),
            ('Task', 'ScheduleFlow', 'RunQueue',
             'remaining = TASK_COUNT', 'remaining = 255',
             'jnext frame index (lit 0x100)', 'jnext frame index (lit 0xff)'),
            ('Task', 'ScheduleFlow', 'IdleBoundary',
             'remaining = remaining - 1', 'remaining = remaining - 2',
             'sat remaining (lit 0x1)', 'sat remaining (lit 0x2)'),
            ('Exec', 'ExecFlow', 'LoadDescent',
             'elfObject interp ctx 1', 'elfObject interp ctx 0',
             'elfObject interp ctx one', 'elfObject interp ctx z'),
            ('Supervisor', 'TrapFlow', 'TrapRetry',
             'if vector == 14 goto user', 'if vector == 13 goto user',
             'eq vector (lit 0xe) (ret (lit 0x0))', 'eq vector (lit 0xd) (ret (lit 0x0))'),
            ('Supervisor', 'TrapFlow', 'TrapRoute',
             'if vector == 32 goto tick', 'if vector == 33 goto tick',
             'eq vector (lit 0x20) tick', 'eq vector (lit 0x21) tick'),
            ('Poll', 'PollFlow', 'Select',
             'ptr = load64 frame Frame_r10', 'ptr = load64 frame Frame_rcx',
             'read64 frame (lit 0x28) ret', 'read64 frame (lit 0x60) ret'),
            ('Pages', 'DemandFlow', 'WalkRights',
             'if error == 6 goto write', 'if error == 7 goto write',
             'eq err (lit 0x6)', 'eq err (lit 0x7)'),
        )
        for module, flow, law, proc, bad_proc, plan, bad_plan in cases:
            with self.subTest(law=law):
                baseline = self._valid_frame(module)
                for source, old, new in ((module, proc, bad_proc), (flow, plan, bad_plan)):
                    path = self.cwd / (source + '.form')
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(old.encode()), 1, source)
                    path.write_bytes(raw.replace(old.encode(), new.encode()))
                self._assert_repinned_rejected(baseline, (law + 'Checked').encode())

    def test_pages_requires_unused_entry_peer(self):
        # Pages does not import the boot entry. Both outputs still require
        # its pinned source, even when the requested root is unchanged.
        for mode in ('--proof-frame', '--assembly'):
            with self.subTest(mode=mode):
                _, check, frame, good = self._valid_frame('Pages', mode)
                entry = self.cwd / 'Entry.form'
                entry.write_bytes(entry.read_bytes() + b'# stale boot peer\n')
                stale = check()
                self.assertEqual(stale.returncode, 1, stale.stderr)
                self.assertRegex(stale.stderr, rb'^architecture source closure differs; computed SHA256: [0-9a-f]{64}\n\Z')
                self.assertEqual(frame.read_bytes(), good)

    def test_pages_requires_publish_result(self):
        theorem = (b'theorem Result_pgPublish (phys perms prior : W64) : '
                   b'WSame (pgPublish phys perms prior) (Spec_pgPublish phys perms prior) := by rfl')
        # The original proof is by rfl: actual and spec coincide definitionally.
        # Make the spec disagree so reflexive evidence cannot satisfy ArchResult.
        spec = (b'def Spec_pgPublish (phys perms prior : W64) : W64 :=\n'
                b'  wOr (wAnd 0x0010000000000000 prior) (Spec_pgEntry phys perms)')
        for mode in ('--proof-frame', '--assembly'):
            with self.subTest(mode=mode):
                baseline = self._valid_frame('Pages', mode)
                results = self.cwd / 'LeafResults.form'
                raw = results.read_bytes()
                self.assertEqual(raw.count(theorem), 1)
                self.assertEqual(raw.count(spec), 1)
                raw = raw.replace(spec, spec.replace(b'0x0010000000000000', b'0x0000000000000000'))
                results.write_bytes(raw.replace(theorem, theorem.replace(b'Spec_pgPublish', b'pgPublish')))
                self._assert_repinned_rejected(baseline, b'ArchResult_pgPublish')

    def test_machine_specializations_require_flow(self):
        self._check_flows('Supervisor', [
            (b'kZero', b'call kFill dst 0 bytes', b'call kFill dst 1 bytes'),
            (b'kVacant', b'if n == 0 goto vacant', b'if n == 0 goto occupied'),
            (b'kVacant', b'if matched != n', b'if matched == n'),
            (b'kFlush', b'call kSwitch root', b'call kSwitch 0'),
        ])

    def test_pages_requires_flow(self):
        self._check_flows('Pages', [
            (b'pgFill', b'store64 slot bits', b'store64 slot phys'),
            (b'pgFill', b'store64 slot bits\ncall kInvalidate va',
             b'call kInvalidate va\nstore64 slot bits'),
            (b'pgFill', b'if ok == 0 goto bad', b'if ok != 0 goto bad'),
            (b'pgTake', b'store64 head link', b'store64 head frame'),
            (b'pgLimit', b'if count > room goto bad', b'if count >= room goto bad'),
            (b'pgEdit_inspect', b'tmp = call pgJoined bits perms', b'tmp = call pgJoined bits bits'),
            (b'pgEdit_emit', b'merged = call pgJoined bits perms', b'merged = call pgJoined bits bits'),
            (b'pgEdit_emit', b'kCopy frame tmp 4096', b'kCopy frame tmp 4095'),
            (b'pgEdit_emit', b'pgPublish phys merged bits', b'pgPublish phys perms bits'),
            (b'vmDiscard_check', b'flags = bits & pgFileOrPast', b'flags = bits & Pte_past_mask'),
            (b'pgBytes_transfer', b'src = src + chunk', b'src = src + count'),
        ])

    def test_syscall_requires_flow(self):
        self._check_flows('Linux', [
            (b'linuxCall', b'n = load64 frame Frame_rax', b'n = load64 frame Frame_rdi'),
            (b'linuxCall', b'Gate_pollCall goto pollCall', b'Gate_pipeCall goto pollCall'),
            (b'linuxCall', b'0 -% 38', b'0 -% 22'),
            (b'linuxCall', b'call userOk ptr 8 1', b'call userOk ptr 8 0'),
        ])
        self._check_flows('Memory', [
            (b'memCall', b'flags = load64 frame Frame_r10', b'flags = load64 frame Frame_rcx'),
            (b'memCall', b't = load64 frame Frame_r10', b't = load64 frame Frame_rcx'),
            (b'memCall', b'call memMap a n p flags fd off', b'call memMap a n p flags off fd'),
            (b'memCall_range', b't = call PageAllowed p', b't = call PageAllowed a'),
            (b'memPlace_scan', b'budget = budget - n', b'budget = budget + n'),
            (b'memBreak', b'store64 s target 8', b'store64 s target 16'),
        ])

    def test_generated_routes_and_policy_require_exact_meaning(self):
        for module, source, old, new, declaration in [
            ('Linux', 'Routes.form', b'pid : 39;', b'pid : 39 136;', b'DispatchLaw'),
            ('Pages', 'PolicyFlow.form', b'PolicyBit 0x3f', b'PolicyBit 0x3e', b'ArchFlow_PageAllowed'),
        ]:
            with self.subTest(module=module, declaration=declaration):
                baseline = self._valid_frame(module)
                path = self.cwd / source
                raw = path.read_bytes()
                self.assertEqual(raw.count(old), 1)
                path.write_bytes(raw.replace(old, new))
                self._assert_repinned_rejected(baseline, declaration)

    def test_syscall_catalog(self):
        # Form checks the keys and tags. Also catch a renamed binder or a
        # stale published name, tier, implementation link or handler group.
        policy = Path(__file__).with_name('SyscallPolicy.form').read_text()
        rows = re.findall(r'let sys_(\w+) := (core|compat) Gate_K(\d+) Gate_(\w+) ', policy)
        self.assertEqual(len(rows), 317)
        routes = Path(__file__).with_name('Routes.form').read_text()
        selectors = [(int(key), tag) for tag, keys in
                     re.findall(r'(?m)^  (\w+) : ([0-9 ]+);?$', routes)
                     for key in keys.split()]
        self.assertCountEqual(selectors, [(int(k), g) for _, _, k, g in rows])
        table = dict(selectors)
        holes = set(range(512)) - table.keys()
        self.assertEqual(table.keys() | holes, set(range(512)))
        self.assertEqual(len(holes), 195)
        self.assertEqual(sum(t == 'core' for _, t, _, _ in rows), 279)
        self.assertEqual(len({name for name, *_ in rows}), len(rows))
        self.assertEqual(len({int(key) for _, _, key, _ in rows}), len(rows))
        self.assertEqual(len({group for _, _, _, group in rows}), 34)
        self.assertEqual(sum(tier == 'compat' for _, tier, _, _ in rows), 38)
        dispatcher = Path(__file__).with_name('Linux.form').read_text()
        forwarded = dict(re.findall(r'(?m)^(\w+):\nresult = call (\w+) frame$', dispatcher))
        document = machine.ROOT / 'docs/LINUX-SYSCALLS.md'
        summary = document.read_text().split('## Diagnosing', 1)[0]
        self.assertIn(f'**{len(rows)} routed numbers**, not {len(rows)}', summary)
        self.assertIn(f'{len(rows) - 38} **core** entries from the **38**', summary)
        self.assertIn(f'**{len(holes)} holes** below 512', summary)
        published = []
        for line in document.read_text().splitlines():
            if not line.startswith('| ['):
                continue
            _, group, core, compat, _, _ = (cell.strip() for cell in line.split('|'))
            match = re.fullmatch(r'\[(\w+)\]\((\.\./scripts/kernel/\w+\.form)\)', group)
            self.assertIsNotNone(match, line)
            tag, source = match[1], document.parent / match[2]
            self.assertIn(f'if op == Gate_{tag} goto {tag}\n', dispatcher)
            if tag in forwarded:
                self.assertIn(f'proc {forwarded[tag]} frame\n', source.read_text(), group)
            else:
                self.assertEqual(source.name, 'Linux.form', group)
            for tier, calls in [('core', core), ('compat', compat)]:
                if calls == '—':
                    continue
                for call in calls.split(', '):
                    entry = re.fullmatch(r'`(\d+) (\w+)`', call)
                    self.assertIsNotNone(entry, call)
                    published.append((entry[2], tier, entry[1], tag))
        self.assertCountEqual(published, rows)

        # A service is a second choice made on the original register, not
        # a single implementation for every number sharing this primary tag.
        self.assertIn('\nservices:\nresult = call serviceCall frame n\nreturn result\n', dispatcher)
        services = Path(__file__).with_name('Services.form').read_text()
        self.assertIn('proc serviceCall frame n\n', services)
        forwarded = dict(re.findall(r'(?m)^(\w+):\nresult = call (\w+) frame$', services))
        choices = services.split('\nunsupported:\n', 1)[0]
        selected = re.findall(r'(?m)^if n == (\d+) goto (\w+)$', choices)
        self.assertCountEqual([n for n, _ in selected],
                              [n for _, _, n, tag in rows if tag == 'services'])
        documented = []
        seen = set()
        for line in document.read_text().splitlines():
            if not line.startswith('| `'):
                continue
            _, method, numbers, link, _, _ = (cell.strip() for cell in line.split('|'))
            match = re.fullmatch(r'`(\w+)`', method)
            self.assertIsNotNone(match, line)
            name = match[1]
            self.assertNotIn(name, seen)
            seen.add(name)
            target = {'rangeHintsCall': 'rangeMemCall'}.get(name, name)
            self.assertEqual(forwarded.get(name), target, line)
            source = re.fullmatch(r'\[(\w+)\]\(\.\./scripts/kernel/\1\.form\)', link)
            self.assertIsNotNone(source, line)
            implementation = Path(__file__).with_name(source[1] + '.form')
            self.assertIn(f'proc {target} frame\n', implementation.read_text(), line)
            documented.extend((n, name) for n in numbers.split(', '))
        self.assertCountEqual(documented, selected)

    def test_syscall_boundary(self):
        # Give ustat(136) a route, changing even the independent decision
        # tree to agree. Then try admitting it as a compatibility exception.
        alias = (
            ('Routes', 'storageCall : 137 138', 'storageCall : 136 137 138'),
            ('DispatchLaw', '(b1 (b0 miss storageCall) (b0 storageCall miss))',
             '(b1 (b0 miss storageCall) storageCall)'),
        )
        add = ('SyscallPolicy', 'let sys_statfs := core Gate_K137 Gate_storageCall sys_personality;',
               'let sys_ustat := compat Gate_K136 Gate_storageCall sys_personality;\n'
               '  let sys_statfs := core Gate_K137 Gate_storageCall sys_ustat;')
        cases = (
            (b'syscallExact', alias),
            (b'syscallCompat', (*alias, add)),
            # Same numbers, counts and tags, different exception set.
            (b'syscallCompat', (('SyscallPolicy', 'compat Gate_K2 ', 'core Gate_K2 '),
                                ('SyscallPolicy', 'core Gate_K257 ', 'compat Gate_K257 '))),
            (b'syscallCompat', (('SyscallPolicy', 'compat Gate_K270 ', 'core Gate_K270 '),
                                ('SyscallPolicy', 'core Gate_K271 ', 'compat Gate_K271 '))),
            (b'syscallExact', (('SyscallPolicy', 'Gate_K2 Gate_fdCall', 'Gate_K2 Gate_statCall'),)),
            (b'syscallExact', (('SyscallPolicy', 'Gate_K1 Gate_fdCall', 'Gate_K0 Gate_fdCall'),)),
            (b'syscallRange', (('LinuxFlow', 'lt key (lit 0x200)', 'lt key (lit 0x201)'),)),
            (b'syscallTable', (('LinuxFlow', 'sat b (lit 0x30)', 'sat b (lit 0x31)'),)),
            (b'syscallTable', (('LinuxFlow', 'read8 (plus table key)', 'read8 table'),)),
            # Change the implementation and its source-matched plan together.
            (b'syscallRefusal', (('Linux', 'op = call Gate n', 'op = call Gate 39'),
                                 ('LinuxFlow', 'gate number (fun (tag : V)', 'gate (lit 0x27) (fun (tag : V)'))),
            (b'syscallRefusal', (('Linux', '0 -% 38', '0 -% 22'),
                                 ('LinuxFlow', 'services (fail (lit 0x26)', 'services (fail (lit 0x16)'))),
            (b'syscallRefusal', (('Linux', 'n = load64 frame Frame_rax', 'n = load64 frame Frame_rdi'),
                                 ('LinuxFlow', 'read64 frame (lit 0x70)', 'read64 frame (lit 0x48)'))),
        )
        cases += tuple(
            (b'syscallExact', (('SyscallPolicy', f'Gate_K{key} Gate_storageCall',
                                f'Gate_K{key} Gate_statCall'),))
            for key in (166, 429, 430, 431, 432)
        )
        baseline = self._valid_frame('Linux')
        for law, changes in cases:
            with self.subTest(law=law, changes=changes):
                for module, old, new in changes:
                    path = self.cwd / (module + '.form')
                    text = path.read_text()
                    self.assertEqual(text.count(old), 1)
                    path.write_text(text.replace(old, new))
                self._assert_repinned_rejected(baseline, law)
            for module in {'Architecture', *(name for name, _, _ in changes)}:
                path = self.cwd / (module + '.form')
                shutil.copyfile(Path(__file__).with_name(path.name), path)

    def test_boot_and_readiness_require_flow(self):
        # Copy in and out now use the same checked R10 selector. Challenge
        # the selector and both uses, so swapping either index still fails.
        self._check_flows('Poll', [
            (b'pollPick', b'Frame_r10', b'Frame_rcx'),
            (b'pollSets_prepare', b'goto prepared\nptr = call pollPick frame i',
             b'goto prepared\nptr = call pollPick frame n'),
            (b'pollSets_copySet', b'goto done\nptr = call pollPick frame i',
             b'goto done\nptr = call pollPick frame count'),
            (b'fdReady', b'access == 1', b'access == 2'),
        ])

    def test_console_requires_flow(self):
        self._check_flows('TtyNodes', [
            (b'ptyNodes', b'nsAdd p 0x21b6 p 0 0\ngoto registered',
             b'nsAdd p 0x81b6 p 0 0\ngoto registered'),
            (b'ptyDev', b'return 0x501', b'return 0x500'),
        ])
        self._check_flows('Stat', [(b'statRdev', b'call ptyDev p', b'call ptyDev node')])
        self._check_flows('Device', [(b'fdTransfer_start', b'off = 1', b'off = 2')])

    def test_archive_boot_requires_flow(self):
        self._check_flows('Archive', [
            (b'imageBoot', b'size = load64 ptr 8', b'size = load64 ptr 16'),
        ])
        self._check_flows('Supervisor', [
            (b'kernelStart_alloc', b'argc = load64 ptr 24', b'argc = load64 ptr 32'),
        ])

    def test_task_and_signal_frames_require_flow(self):
        self._check_flows('Task', [
            (b'taskTid', b't = load64 t 8', b't = load64 t 16'),
            (b'taskFrame', b'0x202 Frame_flags', b'0x2 Frame_flags'),
        ])
        self._check_flows('Delivery', [
            (b'signalReturn_checkFp', b'fp = load64 mc 184', b'fp = load64 mc 176'),
        ])

    def _check_flows(self, module, cases):
        baseline = self._valid_frame(module)
        source = self.cwd / (module + '.form')
        original = source.read_bytes()
        for segment, old, new in cases:
            with self.subTest(segment=segment, replacement=new):
                start = re.search(rb'(?m)^proc ' + segment.partition(b'_')[0] + rb'\b', original).start()
                end = original.index(b'\nend\n', start)
                body = original[start:end]
                self.assertEqual(body.count(old), 1)
                source.write_bytes(original[:start] + body.replace(old, new) + original[end:])
                self._assert_repinned_rejected(baseline, b'ArchFlow_' + segment)

    def test_host_builder_requires_architecture(self):
        marker = b'system implements Architecture\n'
        cases = [
            ('Entry', lambda raw: raw.replace(marker, b'system\n', 1), b'required system architecture'),
            ('Frame', lambda raw: raw + b'# stale import\n', b'architecture source closure differs'),
            ('SyscallPolicy', lambda raw: None, b'expected a regular sibling module'),
            ('SyscallRefusal', lambda raw: raw + b'# stale law\n', b'architecture source closure differs'),
            ('Architecture', lambda raw: raw + b'law Extra : True\n', b'architecture profile or pin'),
        ]
        for stem, mutate, diagnostic in cases:
            with self.subTest(stem=stem):
                work = self.cwd / stem
                src = work / 'src'
                src.mkdir(parents=True)
                for path in Path(__file__).resolve().parent.glob('*.form'):
                    shutil.copyfile(path, src / path.name)
                target = src / f'{stem}.form'
                original = target.read_bytes()
                changed = mutate(original)
                self.assertNotEqual(changed, original)
                if changed is None:
                    target.unlink()
                else:
                    target.write_bytes(changed)
                image = work / 'form-kernel.elf'
                if stem != 'Entry':
                    image.write_bytes(b'prior image')
                result = subprocess.run([FormKernel.artifacts / 'Build', machine.ROOT / 'form', src],
                                        cwd=work, stdin=subprocess.DEVNULL, capture_output=True, timeout=1200)
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn(diagnostic, result.stderr)
                self.assertFalse((work / 'kernel').exists())
                if stem == 'Entry':
                    self.assertFalse(image.exists())
                else:
                    self.assertEqual(image.read_bytes(), b'prior image')


class FormApplications(unittest.TestCase):
    """Explicit KVM workstation profile, independent of resident TCG tests."""

    # Workload probes use these for paired host rejections and live guests
    # in one fixture. Do not inherit or rerun the host-only test cases.
    _valid_frame = FormArchitecture._valid_frame
    _assert_repinned_rejected = FormArchitecture._assert_repinned_rejected
    _check_flows = FormArchitecture._check_flows

    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)
        self.args = [FormKernel.artifacts / 'form-kernel', '--kvm', '--report', '--memory', '3072']

    def elf(self, guest, host=None):
        self.args.extend(['--elf', guest, host or guest])

    def data(self, guest, host=None):
        self.args.extend(['--file', guest, host or guest])

    def launch(self, *cmd, **env):
        for key, value in env.items():
            self.args.extend(['--env', f'{key}={value}'])
        result = subprocess.run([*self.args, '--', *cmd], cwd=self.cwd, env={'PATH': '/usr/bin:/bin'},
                                stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        trailer = '\nForm Kernel: exit 0x0 \n'
        self.assertTrue(result.stdout.endswith(trailer), result.stdout)
        return result.stdout.removesuffix(trailer)

    def toolchain(self):
        archive = subprocess.check_output(['/usr/bin/cc', '-print-libgcc-file-name'],
                                          stdin=subprocess.DEVNULL, text=True, timeout=5,
                                          env={'PATH': '/usr/bin:/bin'}).strip()
        gcc = Path(archive).parent
        lib = Path('/usr/lib')
        self.assertEqual(gcc.parent, lib / 'gcc/x86_64-pc-linux-gnu')
        for path in ['/bin/sh', '/usr/bin/cc', '/usr/bin/as', '/usr/bin/ld',
                     '/bin/cat', gcc / 'collect2']:
            self.elf(path)
        names = ['libc.so', 'libc_nonshared.a', 'libdl.a', 'librt.a', 'libm.so', 'libmvec.so.1',
                 'libpthread.a', 'libutil.a', 'libpthread.so.0', 'libdl.so.2', 'libgcc_s.so']
        for path in [*gcc.glob('crt*.o'), *gcc.glob('libgcc*.a'), *gcc.glob('libgcc*.so'),
                     *lib.glob('*crt*.o'), *(lib / name for name in names)]:
            if path.is_file():
                self.data(path)
        self.elf(gcc / 'liblto_plugin.so')
        self.elf('/usr/bin/ld.bfd')
        return lib, gcc

    def test_proof_frames(self):
        """Match Linux frames and preserve the last good frame on a type error."""
        self.args.remove('--report')
        compiler = machine.ROOT / 'form'
        self.data('/form', compiler)
        self.elf('/bin/sh')
        self.elf('/bin/cat')
        frame = self.cwd / 'frame'
        expected = []
        for name in ('XpsTiming.form', 'ResidentAgenda.form'):
            source = machine.ROOT / 'FormLang' / name
            self.data('/' + name, source)
            subprocess.run([compiler, '--proof-frame', source, frame], cwd=self.cwd,
                           capture_output=True, check=True, timeout=30)
            expected.append(frame.read_bytes())
            self.assertTrue(expected[-1])

        # Dependency numbers are local to each theorem. Leave the type intact.
        header, proof = (machine.ROOT / 'FormLang/ResidentAgenda.form').read_text().rsplit(':=', 1)
        deps = dict(re.findall(r'^# (d\d+) (\S+)$', header.rsplit(':=', 1)[1], re.M))
        ids = {name: key for key, name in deps.items()}
        lawful = ids['List.instLawfulGetElemNatLtLength@0']
        wrong = ids['List.instGetElem?NatLtLength@0']
        proof, count = re.subn(rf'\b{lawful}\b', wrong, proof)
        self.assertEqual(count, 1)
        bad = self.cwd / 'bad.form'
        bad.write_text(header + ':=' + proof)
        self.data('/bad.form', bad)
        script = '''
/form --proof-frame /XpsTiming.form frame >&2
cat frame
/form --proof-frame /ResidentAgenda.form frame >&2
cat frame
if /form --proof-frame /bad.form frame >&2; then exit 1; fi
cat frame
'''
        result = subprocess.run([*self.args, '--', '/bin/sh', '-ec', script], cwd=self.cwd,
                                stdin=subprocess.DEVNULL, env={'PATH': '/usr/bin:/bin'},
                                capture_output=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stderr[-500:])
        self.assertIn(b'declaration M_T1_atIndex failed type checking', result.stderr)
        self.assertTrue(result.stdout == b''.join(expected) + expected[-1], 'guest frame mismatch')

    def test_self_host(self):
        """Rebuild the running compiler twice, then the builder and its entire supervisor."""
        self.args.remove('--report')
        # On a busy host the two compiler generations and the full supervisor
        # can take over five minutes even on KVM. Bound only this job.
        self.args.extend(['--ticks', '60000', '--wall-ms', '660000'])
        root = machine.ROOT
        self.data('/form', root / 'form')
        for name in ['/bin/sh', '/usr/bin/as', '/usr/bin/ld', '/usr/bin/objcopy', '/usr/bin/cat']:
            self.elf(name)
        for rel, base in [('bootstrap', root / 'bootstrap'), ('src', root / 'scripts/kernel')]:
            inputs = self.cwd / rel
            inputs.mkdir()
            for source in sorted(base.glob('*.form')):
                shutil.copyfile(source, inputs / source.name)
            self.args.extend(['--tree', '/' + rel, inputs])
        shutil.copyfile(root / 'bootstrap/host.txt', self.cwd / 'bootstrap/host.txt')
        # Supply neither the host builder nor the linked image to the VM. A
        # wrong generation must not be able to copy the expected outputs.
        publisher = (root / 'scripts/kernel/build.sh').read_text()
        builder_arch, = re.findall(r"^  builder_arch='(2:[a-f0-9]{64}:[a-f0-9]{64} BuildHost Build)'$",
                                   publisher, re.M)
        script = f'''
/form --rebuild next --reference form >&2
/next --rebuild third --reference next >&2
/third --assembly-set --architecture '{builder_arch}' /src/BuildHost.form . >builder.log
as --64 -o Build.o BuildHost.s Build.s
ld -z noexecstack -o Build Build.o
/Build /third /src >log
cat next third Build form-kernel.elf builder.log log
'''
        result = subprocess.run([*self.args, '--env', 'LC_ALL=C', '--', '/bin/sh', '-ec', script],
                                stdin=subprocess.DEVNULL, cwd=self.cwd, env={'PATH': '/usr/bin:/bin'},
                                capture_output=True, timeout=680)
        self.assertEqual(result.returncode, 0, result.stderr[-500:])
        offset = 0
        for path in [root / 'form', root / 'form', FormKernel.artifacts / 'Build',
                     FormKernel.artifacts / 'form-kernel.elf']:
            expected = path.read_bytes()
            self.assertTrue(result.stdout[offset:offset + len(expected)] == expected,
                            f'guest {path.name} differs at stream segment {offset}')
            offset += len(expected)
        # Build emits the assembly-set ledger on stdout. Extract the same
        # suffix as build.sh, then independently bind it to the guest ELF.
        log = result.stdout[offset:]
        starts = list(re.finditer(rb'^target=x86-64-system ', log, re.M))
        self.assertEqual(len(starts), 2)
        builder_work = (FormKernel.artifacts / 'Build.work').read_bytes()
        self.assertTrue(log[starts[0].start():].startswith(builder_work), 'guest builder work differs')
        ledger = log[starts[1].start():]
        self.assertTrue(ledger == (FormKernel.artifacts / 'form-kernel.work').read_bytes(),
                        'guest work differs')
        image, work, model = (self.cwd / ('guest.' + ext) for ext in ('elf', 'work', 'model'))
        image.write_bytes(result.stdout[offset - len(expected):offset])
        work.write_bytes(ledger)
        subprocess.run(['bash', root / 'scripts/kernel/check-model.sh', image, work, model],
                       env={**os.environ, 'TMPDIR': str(self.cwd), 'LC_ALL': 'C'}, check=True)
        self.assertTrue(model.stat().st_size and
                        model.read_bytes() == (FormKernel.artifacts / 'form-kernel.model').read_bytes(),
                        'guest executable model differs')

    def test_git(self):
        """Commit the input, verify the object database, rebuild from HEAD, and run."""
        self.args.remove('--report')
        self.args.append('--stdin')
        for path in ['/bin/sh', '/usr/bin/git', '/usr/bin/mkdir', '/usr/bin/cat',
                     '/usr/bin/as', '/usr/bin/ld']:
            self.elf(path)
        self.data('/usr/bin/form', machine.ROOT / 'form')
        for setting in ['GIT_CONFIG_NOSYSTEM=1', 'GIT_CONFIG_GLOBAL=/dev/null',
                        'GIT_AUTHOR_NAME=Builder', 'GIT_AUTHOR_EMAIL=offline@example.invalid',
                        'GIT_COMMITTER_NAME=Builder', 'GIT_COMMITTER_EMAIL=offline@example.invalid']:
            self.args.extend(['--env', setting])
        script = '''
mkdir /tmp/src
cd /tmp/src
git init -q --template= --initial-branch=main
cat > example.form
git add example.form
git commit -q -m initial
git fsck --no-progress
git status --porcelain
git log --format=%s --max-count=1
printf broken >example.form
git show HEAD:example.form >/tmp/main.form
form --assembly /tmp/main.form /tmp/a.s --unverified >/tmp/build.log
as -o /tmp/a.o /tmp/a.s
ld -o /tmp/app /tmp/a.o
/tmp/app
'''
        source = (machine.ROOT / 'scripts/kernel/Probe.form').read_bytes()
        result = subprocess.run([*self.args, '--', '/bin/sh', '-ec', script], input=source,
                                cwd=self.cwd, env={'PATH': '/usr/bin:/bin'},
                                capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, b'initial\nFORM PROBE PASS\n', b''))

    def test_gcc(self):
        lib, gcc = self.toolchain()
        self.elf(gcc / 'cc1')
        for path in (lib/'libgcc_s.so.1', lib/'libatomic.so.1', gcc/'libatomic.so', gcc/'libatomic_asneeded.so'):
            if path.is_file():
                self.data(path)
        # Ask the trusted host compiler for header names only. All compilation,
        # linking and execution of the new program happen inside the guest.
        headers = subprocess.check_output(['/usr/bin/cc', '-O2', '-M', '-x', 'c', '-'],
                                          input='#include <stdio.h>\n', text=True, timeout=10,
                                          env={'PATH': '/usr/bin:/bin'}).split()
        self.assertEqual(headers.pop(0), '-:')
        for name in dict.fromkeys(headers):
            if name == '\\':
                continue
            path = Path(name).resolve(strict=True)
            self.assertTrue(path.is_relative_to('/usr/include') or path.is_relative_to(gcc / 'include'))
            self.data(path)
        source = self.cwd / 'demo.c'
        source.write_text('#include <stdio.h>\nint main(void){int n=0; for(int i=1;i<=10;i++) n+=i*i; '
                          'printf("GUEST C %d\\n",n); return n!=385;}\n')
        self.data('/demo.c', source)
        out = self.launch('/bin/sh', '-c', 'cc -O2 -Wall -Werror /demo.c -o /tmp/demo && /tmp/demo')
        self.assertIn('GUEST C 385', out.splitlines())

    def test_ninja_cpp(self):
        """Two independent compilations, a link, exception unwinding and an incremental check."""
        lib, gcc = self.toolchain()
        self.elf(gcc/'cc1plus')
        self.elf('/usr/bin/g++')
        self.elf('/usr/bin/ninja')
        self.data('/usr/include/stdc-predef.h')
        for path in (lib/'libgcc_s.so.1', lib/'libatomic.so.1', gcc/'libatomic.so',
                     gcc/'libatomic_asneeded.so', gcc/'libstdc++.so', lib/'libstdc++.so.6', lib/'libm.so.6'):
            if path.is_file():
                self.data(path)
        files = {
            'main.cpp': ('extern "C" int puts(const char*); int answer();\n'
                         'int main(){try {throw answer();}catch(int x){if(x!=55)return 1;} '
                         'puts("GUEST CXX 55");}\n'),
            'sum.cpp': ('template<int N>struct Sum {static constexpr int value=N+Sum<N-1>::value;};\n'
                        'template<> struct Sum<0> {static constexpr int value=0;};\n'
                        'int answer(){return Sum<10>::value;}\n'),
            'build.ninja': ('rule cc\n  command = g++ -O2 -Wall -Werror -c $in -o $out\n'
                            'rule link\n  command = g++ $in -o $out\n'
                            'build main.o: cc /main.cpp\nbuild sum.o: cc /sum.cpp\n'
                            'build run: link main.o sum.o\n'),
        }
        for name, text in files.items():
            path = self.cwd / name
            path.write_text(text)
            self.data('/' + name, path)
        build = 'ninja -f /build.ninja -j2'
        lines = self.launch('/bin/sh', '-c', f'cd /tmp && {build} && ./run && {build}').splitlines()
        self.assertEqual(lines[-2:], ['GUEST CXX 55', 'ninja: no work to do.'])

    def test_sqlite(self):
        """Commit, roll back a change, close the process and reopen from a second process."""
        self.elf('/bin/sh')
        self.elf('/usr/bin/sqlite3')
        self.args.remove('--report')
        sql = b'''PRAGMA journal_mode=DELETE;
PRAGMA synchronous=FULL;
CREATE TABLE t(id INTEGER PRIMARY KEY, n TEXT UNIQUE);
BEGIN IMMEDIATE;
WITH RECURSIVE a(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM a WHERE i<512)
INSERT INTO t SELECT i, printf('row-%06d',i) FROM a;
COMMIT;
BEGIN;
UPDATE t SET n=n||'!';
ROLLBACK;
'''
        check = 'SELECT count(*),sum(id),min(n),max(n) FROM t; PRAGMA integrity_check;'
        cmd = f'sqlite3 -batch -bail /tmp/t.db && sqlite3 -batch -bail /tmp/t.db "{check}"'
        result = subprocess.run([*self.args, '--stdin', '--', '/bin/sh', '-c', cmd],
                                cwd=self.cwd, env={'PATH': '/usr/bin:/bin'}, input=sql,
                                capture_output=True, timeout=45)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (0, b'delete\n512|131328|row-000001|row-000512\nok\n', b''))

    def test_cargo_offline(self):
        lib, _ = self.toolchain()
        self.elf('/usr/bin/rustc')
        for path in (lib / 'rustlib/x86_64-unknown-linux-gnu/lib').iterdir():
            if path.suffix in ('.rlib', '.rmeta') and 'rustc_public' not in path.name:
                self.data(path)
        source = self.cwd / 'main.rs'
        source.write_text('fn main(){let a=(1..=10).map(|i|i*i).sum::<u32>();println!("GUEST RUST {a}");}\n')
        self.data('/hello.rs', source)
        self.elf('/usr/bin/cargo')
        manifest = self.cwd / 'Cargo.toml'
        manifest.write_text('[package]\nname="guest"\nversion="0.1.0"\nedition="2021"\n')
        self.data('/demo/Cargo.toml', manifest)
        self.data('/demo/src/main.rs', source)
        out = self.launch('/bin/sh', '-c', 'cd /demo && cargo build -j1 --offline && ./target/debug/guest',
                          CARGO_NET_OFFLINE='true', CARGO_HOME='/tmp/cargo', RUSTC='/usr/bin/rustc',
                          RUSTFLAGS='-C linker=/usr/bin/cc -C link-arg=-fuse-ld=bfd',
                          CARGO_INCREMENTAL='0', RUST_BACKTRACE='0')
        self.assertIn('GUEST RUST 385', out.splitlines())

    # The service returns DONE only after receiving a tool response with
    # the assembly, execution and exit markers. Don't accept chat text alone.
    TOOL_JOB = '''
/srv | {
    read -r ready; test "$ready" = READY
    jcode run --no-update --no-serverless --provider lmstudio -m local --tools bash --json \
        'Compile and execute the Form probe using the supplied build command, and report the result.' </dev/null &
    job=$!
    read -r result || exit 71
    test "$result" = DONE
    wait "$job"
}
'''

    def test_jcode_tool(self):
        """Real agent and shell, deterministic two-turn provider, entirely in the VM."""
        self.args.remove('--report')
        self.args.extend(['--wall-ms', '15000'])
        self.elf('/bin/jcode', Path.home() / '.local/bin/jcode')
        for exe in ['/bin/sh', '/bin/bash', '/usr/bin/bash', '/usr/bin/as', '/usr/bin/ld']:
            self.elf(exe)
        self.data('/usr/bin/form', machine.ROOT / 'form')
        self.data('/srv', FormKernel.artifacts / 'ToolService')
        for name, value in [('hosts', '127.0.0.1 localhost\n'), ('nsswitch.conf', 'hosts: files\n')]:
            path = self.cwd / name
            path.write_text(value)
            self.data('/etc/' + name, path)
        for setting in ['HOME=/tmp', 'JCODE_NO_TELEMETRY=1', 'JCODE_NO_UPDATE=1', 'TERM=dumb',
                        'LANG=C', 'PATH=/usr/bin:/bin', 'LMSTUDIO_BASE_URL=http://127.0.0.1:1234/v1',
                        'LMSTUDIO_API_BASE=http://127.0.0.1:1234/v1']:
            self.args.extend(['--env', setting])
        script = self.TOOL_JOB
        probe = self.cwd / 'probe.form'
        self.data('/probe.form', probe)
        source = (machine.ROOT / 'scripts/kernel/Probe.form').read_bytes()
        for good in [True, False]:
            probe.write_bytes(source if good else source.replace(b'FORM PROBE PASS', b'FORM PROBE MISS'))
            result = subprocess.run([*self.args, '--', '/bin/sh', '-ec', script], cwd=self.cwd,
                                    env={'PATH': '/usr/bin:/bin'}, stdin=subprocess.DEVNULL,
                                    capture_output=True, timeout=30)
            self.assertEqual(result.returncode, 0 if good else 71, result.stderr[-500:])
            if not good:
                self.assertNotIn(b'FORM GUEST', result.stdout)
                continue
            self.assertEqual(result.stderr, b'')
            turn = json.loads(result.stdout)
            self.assertTrue(turn['session_id'])
            self.assertEqual((turn['provider'], turn['model'], turn['text']),
                             ('lmstudio', 'local', 'FORM GUEST'))

    def test_jcode_memory(self):
        self.elf('/bin/sh')
        self.elf('/bin/cat')
        self.elf('/bin/jcode', Path.home() / '.local/bin/jcode')
        stamp = '2026-12-17T12:00:00Z'
        item = dict(access_count=0, category='fact', content='Form Kernel offline test',
                    created_at=stamp, id='form-kernel', scope='global', tags=['offline'], updated_at=stamp)
        cmd = (f"echo '{json.dumps([item])}' > /tmp/in && jcode memory import --scope global /tmp/in && "
               'jcode memory stats && jcode memory export /tmp/out && cat /tmp/out')
        out = self.launch('/bin/sh', '-c', cmd, HOME='/tmp', LANG='C', PATH='/usr/bin:/bin',
                          JCODE_NO_TELEMETRY='1')
        stats, marker, payload = out.partition('\nExported 1 memories to /tmp/out\n')
        self.assertTrue(marker, out)
        for line in ['Imported 1 memories (0 skipped)', '  Project memories: 0',
                     '  Global memories:  1', '  Total:            1', '  Unique tags:      1']:
            self.assertIn(line, stats.splitlines())
        entries = json.loads(payload)
        self.assertIsInstance(entries, list)
        self.assertEqual(len(entries), 1)
        for key in ('id', 'content', 'category', 'tags'):
            self.assertEqual(entries[0][key], item[key])

    def test_python(self):
        # Bind only the standard-library packages for this offline workload,
        # never the caller's environment, site-packages or home directory.
        exe = '/usr/bin/python3'
        lib = Path(subprocess.check_output([exe, '-IBS', '-c',
                       'import sysconfig; print(sysconfig.get_path("stdlib"))'],
                       stdin=subprocess.DEVNULL, text=True, timeout=5,
                       env={'PATH': '/usr/bin:/bin'}).strip())
        self.assertEqual(lib.parent, Path('/usr/lib'))
        self.elf(exe)
        self.elf('/usr/bin/echo')
        for package in ('.', 'encodings', 'string', 'json', 're', 'collections', 'concurrent',
                        'concurrent/futures', 'asyncio', 'logging', 'email', 'email/mime',
                        'urllib', 'http', 'importlib', 'pathlib', 'sqlite3'):
            for source in sorted((lib / package).glob('*.py')):
                self.data(source)
        modules = {'_asyncio', '_bisect', '_heapq', '_interpreters', '_json', '_posixsubprocess',
                   '_random', '_socket', '_sqlite3', '_ssl', '_struct', 'binascii', 'fcntl', 'grp', 'math', 'select'}
        for ext in sorted((lib / 'lib-dynload').glob('*.so')):
            if ext.name.split('.')[0] in modules:
                self.elf(ext)
        code = r"""
import asyncio, fcntl, json, os, pathlib, signal, socket, sqlite3, subprocess, sys, tempfile, threading
# Reject the named-file fallback as well as a missing tmpfile.
with tempfile.TemporaryFile(dir='/tmp') as f:
    assert fcntl.fcntl(f, fcntl.F_GETFL) & os.O_TMPFILE == os.O_TMPFILE
    assert os.fstat(f.fileno()).st_nlink == 0
# A caught, periodic signal must wake the only sleeping task. An armed
# timer survives exec; use a separate process so this test can continue.
alarms = []
signal.signal(signal.SIGALRM, lambda sig, frame: alarms.append(sig))
signal.setitimer(signal.ITIMER_REAL, 0.03, 0.03)
while len(alarms) < 2:
    signal.pause()
signal.setitimer(signal.ITIMER_REAL, 0)
assert all(sig == signal.SIGALRM for sig in alarms)
subprocess.check_call([sys.executable, '-IBS', '-c',
    'import os, signal, sys; signal.alarm(20); os.execv(sys.executable, '
    '[sys.executable, "-IBS", "-c", "import signal; assert 0 < signal.alarm(0) <= 20"])'])
p = pathlib.Path('/tmp/data')
p.write_text(json.dumps(list(range(10))))
x, y = socket.socketpair()
assert x.getsockname() == y.getpeername() == ''
x.close(); y.close()
assert subprocess.check_output(['/usr/bin/echo', 'child']) == b'child\n'
def populate():
    c = sqlite3.connect('/tmp/db')
    c.execute('create table demo (id integer)')
    c.executemany('insert into demo values (?)', [(i,) for i in json.loads(p.read_text())])
    c.commit(); c.close()
t = threading.Thread(target=populate)
t.start(); t.join()
assert sqlite3.connect('/tmp/db').execute('select sum(id) from demo').fetchone() == (45,)
async def plus(reader, writer):
    n = int(await reader.readline())
    writer.write(str(n + 1).encode()); await writer.drain(); writer.close()
async def main():
    srv = await asyncio.start_server(plus, '127.0.0.1', 0)
    r, w = await asyncio.open_connection(*srv.sockets[0].getsockname())
    w.write(b'41\n'); await w.drain()
    assert await r.read() == b'42'
    w.close(); srv.close(); await srv.wait_closed()
asyncio.run(main())
print('GUEST PYTHON PASS')
"""
        out = self.launch(exe, '-IBSu', '-c', code)
        self.assertEqual(out.splitlines(), ['Form Kernel: x86_64', 'GUEST PYTHON PASS'])

    def test_node_loopback(self):
        self.elf('/usr/bin/node')
        script = ("const http = require('node:http');const svc=http.createServer((req,res)=>res.end('form:42'));"
                  "svc.listen(0,'127.0.0.1',()=>{const a=svc.address();"
                  "http.get('http://127.0.0.1:'+a.port+'/',{agent:false},r=>{let s='';r.on('data',b=>s+=b);"
                  "r.on('end',()=>{if(s!='form:42')process.exit(2); console.log('Form loopback: '+s);svc.close()})})})")
        out = self.launch('/usr/bin/node', '--jitless', '-e', script)
        self.assertIn('Form loopback: form:42', out.splitlines())


def benchmark_rows(result, workload):
    tick = rb'([1-9][0-9]*)'
    if workload == 'Bench':
        pattern = b''.join(b'BENCH %d 100000 ' % i + b' '.join([tick]*3) + b'\n'
                           for i in range(1, 10))
        width, divisor = 3, 100000
    else:
        passed = b'FORM PROBE PASS\n'
        pattern = passed + b''.join(passed + b'BUILD %d ' % i + tick + b'\n'
                                    for i in range(7))
        width, divisor = 1, 1
    match = re.fullmatch(pattern, result.stdout)
    if result.returncode or result.stderr or not match:
        raise RuntimeError(f'invalid {workload} run: {result!r}')
    values = [int(v) / divisor for v in match.groups()]
    return [values[i:i+width] for i in range(0, len(values), width)]


def summarize(label, samples):
    quartiles = statistics.quantiles(samples, n=4, method='inclusive')
    print(label, 'n', len(samples), 'p25/median/p75', *(round(q, 4) for q in quartiles))


def benchmark(pairs, cwd):
    print(os.uname(), 'CPU affinity', sorted(os.sched_getaffinity(0)), 'pairs', pairs)
    env = {'PATH': '/usr/bin:/bin', 'LANG': 'C', 'LC_ALL': 'C'}
    tools = ['/bin/sh', '/usr/bin/as', '/usr/bin/ld', '/usr/bin/make']
    inputs = {name: FormKernel.artifacts / name for name in
              ('Bench', 'BuildBench', 'form-kernel', 'form-kernel.elf')}
    inputs['form'] = machine.ROOT / 'form'
    inputs['prog.form'] = machine.ROOT / 'scripts/kernel/Probe.form'
    for name, source in inputs.items():
        shutil.copy(source, cwd / name)
    for name in [*inputs, *tools]:
        print('sha256', hashlib.sha256((cwd / name).read_bytes()).hexdigest(), name)

    monitor = ['./form-kernel', '--kvm', '--memory']
    bench = monitor + ['128', '--file', '/bench', 'Bench', '--', '/bench']
    build = monitor + ['1024', '--wall-ms', '20000']
    for name in ('form', 'prog.form', 'BuildBench'):
        build.extend(['--file', '/' + name, name])
    for path in tools:
        build.extend(['--elf', path, path])
    for key, value in env.items():
        build.extend(['--env', f'{key}={value}'])
    recipe = ('--eval=build:;@./form --assembly prog.form app.s --unverified >build.log && '
              'as -o app.o app.s && ld -o app app.o && ./app')
    make = ['/usr/bin/make', recipe, 'build']
    for workload, commands, labels, timeout in (
            ('Bench', (['./Bench'], bench), ('counter', 'getpid', 'mix'), 15),
            ('BuildBench', (['./BuildBench', *make], build + ['--', '/BuildBench', *make]),
             ('build',), 25)):
        rows, wall = ([], []), ([], [])
        for pair in range(pairs):
            for kvm in (pair % 2, 1 - pair % 2):
                start = time.perf_counter()
                result = subprocess.run(commands[kvm], cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=timeout)
                wall[kvm].append((time.perf_counter() - start) * 1000)
                rows[kvm].extend(benchmark_rows(result, workload))
        for kvm, platform in enumerate(('Linux', 'Form KVM')):
            print(workload, platform)
            for label, column in zip(labels, zip(*rows[kvm])):
                summarize(f'warm TSC ticks/{label} iteration', column)
            summarize('complete including launch (ms)', wall[kvm])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--benchmark', type=int, metavar='PAIRS',
                      help='compare Linux and direct KVM (2..100 alternating pairs)')
    mode.add_argument('--kvm', action='store_true', help='require KVM, never fall back')
    args = parser.parse_args()
    if args.benchmark is not None:
        if not 2 <= args.benchmark <= 100:
            parser.error('--benchmark requires 2..100 pairs')
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            benchmark(args.benchmark, Path(tmp))
        raise SystemExit(0)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Guest)
    suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(FormArchitecture))
    if not args.kvm:
        suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(FormKernel))
    profile = nullcontext()
    if args.kvm:
        suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(FormDirect))
        from kvm_accept import command
        profile = patch.object(machine, 'command', command)
        # The process-loss child runs in the default TCG service suite.
        for case in unittest.defaultTestLoader.getTestCaseNames(Accounts):
            if case != 'test_process_loss_before_ack':
                suite.addTest(Accounts(case))
    print('resident guest:', 'KVM' if args.kvm else 'TCG', flush=True)
    with profile:
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    raise SystemExit(not result.wasSuccessful())
