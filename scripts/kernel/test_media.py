"""Development media compatibility only, not the admitted microvm profile."""
from contextlib import contextmanager, ExitStack
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import signal
import socket
import struct
import subprocess
import tempfile
import time
import unittest
from unittest.mock import patch

import machine
import media
from test_machine import initial, review_for

SEABIOS = Path('/usr/share/qemu/bios-256k.bin')
CODE = Path('/usr/share/OVMF/x64/OVMF_CODE.4m.fd')
VARS = CODE.with_name('OVMF_VARS.4m.fd')
BANNER = b'FORM16\n'
PREAMBLE_LIMIT = 4096


def _memory(stack, name, data, writable=False):
    fd = os.memfd_create(name, os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
    stack.callback(os.close, fd)
    if os.write(fd, data) != len(data):
        raise OSError('short media write')
    seals = fcntl.F_SEAL_SEAL | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK
    fcntl.fcntl(fd, fcntl.F_ADD_SEALS, seals if writable else seals | fcntl.F_SEAL_WRITE)
    return fd


@contextmanager
def _guest(image, uefi):
    uart, peer = socket.socketpair()
    with uart:
        with peer, ExitStack() as launch:
            cd = _memory(launch, 'resident.iso', image)
            fds = [peer.fileno(), cd]
            firmware = ['-bios', SEABIOS]
            fsize = 0
            if uefi:
                template = VARS.read_bytes()
                nvram = _memory(launch, 'disposable-vars', template, writable=True)
                fds.append(nvram)
                fsize = len(template)
                firmware = ['-drive', f'if=pflash,format=raw,unit=0,readonly=on,file={CODE}',
                            '-drive', f'if=pflash,format=raw,unit=1,file=/proc/self/fd/{nvram}']
            acpi = 'on' if uefi else 'off'
            # OVMF sometimes stalled before selecting a DVD under -icount.
            # Keep the normal TCG clock for that firmware, not a boot retry.
            clock = [] if uefi else ['-icount', 'shift=5,sleep=off']
            args = [
                'timeout', '-k', '2s', '45s', 'prlimit', '--core=0', '--nofile=128',
                '--as=2147483648', f'--fsize={fsize}', '--cpu=30', '--',
                'qemu-system-x86_64', '-no-user-config', '-nodefaults',
                '-machine', f'pc,acpi={acpi},usb=off,pic=on,pit=on,hpet=off,'
                            'mem-merge=off,dump-guest-core=off',
                '-cpu', 'qemu64' if uefi else 'qemu64,-apic', '-accel', 'tcg',
                '-smp', '1', '-m', '128M', *clock,
                '-rtc', 'base=2024-01-01T00:00:00,clock=vm',
                '-display', 'none', '-monitor', 'none', '-nic', 'none', '-no-reboot',
                '-chardev', f'socket,id=uart,fd={peer.fileno()}', '-serial', 'chardev:uart',
                '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
                '-drive', f'file=/proc/self/fd/{cd},if=ide,media=cdrom,index=2,format=raw,readonly=on',
                '-boot', 'order=d,strict=on', *firmware,
            ]
            proc = subprocess.Popen(args, pass_fds=fds, start_new_session=True, cwd='/',
                                    env={'PATH': os.environ['PATH'], 'LC_ALL': 'C'},
                                    stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        try:
            yield uart
            status = proc.wait(timeout=5)
            if status != 33:
                raise RuntimeError(f'expected clean resident exit 33, got {status}')
        finally:
            if proc.poll() is None:
                proc.terminate()  # timeout forwards TERM to its process group.
                try:
                    proc.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait(timeout=5)


class Wire:
    """Count the resident exchange, keeping OVMF's COM1 chatter separate."""
    def __init__(self, uart, uefi):
        self.sock = uart
        self.sent = self.received = self.preamble = 0
        self.pending = bytearray()
        if uefi:
            end = time.monotonic() + machine.TIMEOUT
            while not self.pending.endswith(BANNER):
                if len(self.pending) >= PREAMBLE_LIMIT + len(BANNER):
                    raise RuntimeError('oversized firmware preamble')
                try:
                    self.pending += machine._receive(uart, 1, end)
                except TimeoutError as error:
                    raise TimeoutError(f'no banner after {len(self.pending)} firmware bytes') from error
            self.preamble = len(self.pending) - len(BANNER)
            del self.pending[:self.preamble]  # Machine must still match the actual banner.

    def settimeout(self, timeout):
        self.sock.settimeout(timeout)

    def sendall(self, data):
        self.sock.sendall(data)
        self.sent += len(data)

    def recv(self, n):
        if self.pending:
            data = bytes(self.pending[:n])
            del self.pending[:n]
        else:
            data = self.sock.recv(n)
        self.received += len(data)
        return data


def _packet(epoch, code, arg=0, cancel=False):
    return struct.pack('<QBBH', epoch, cancel, arg, len(code)) + code


class ResidentMedia(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = machine.IMAGE.stat()
        cls.elf = media._resident()
        checked = media.build()
        cls.image = media.ISO.read_bytes()
        if cls.image != checked:
            raise RuntimeError('published ISO differs from verified media')
        print(f'Development ISO: {len(cls.image)} bytes, SHA-256 {sha256(cls.image).hexdigest()}',
              flush=True)

    def test_reproducible_and_unchanged(self):
        self.assertTrue(media.build() == self.image == media.ISO.read_bytes())
        after = machine.IMAGE.stat()
        self.assertTrue(os.path.samestat(self.before, after))
        self.assertEqual(self.before.st_ctime_ns, after.st_ctime_ns)
        self.assertTrue(self.elf == machine.IMAGE.read_bytes())
        self.assertEqual(sha256(self.elf).hexdigest(), machine.SHA256)

    def test_wrong_source_preserves_output(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            source = Path(tmp) / 'other.elf'
            source.write_bytes(self.elf[:-1] + bytes([self.elf[-1] ^ 1]))
            with patch.object(machine, 'IMAGE', source), self.assertRaisesRegex(RuntimeError, 'witness'):
                media.build()
        self.assertTrue(media.ISO.read_bytes() == self.image)

    def test_extracted_mutations(self):
        for name, block in [('ELF', self.elf), ('config', media.CONFIG)]:
            scratch = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
            with self.subTest(name=name), scratch as tmp:
                self.assertEqual(self.image.count(block), 1)
                work = Path(tmp)
                iso = work / 'other.iso'
                other = bytearray(self.image)
                other[other.index(block) + len(block) - 1] ^= 1
                iso.write_bytes(other)
                with self.assertRaisesRegex(RuntimeError, 'extracted resident'):
                    media._verify(work, iso, self.elf)

    def test_sealed_cd(self):
        with ExitStack() as stack:
            fd = _memory(stack, 'test-iso', self.image)
            with self.assertRaises(PermissionError):
                os.pwrite(fd, b'!', 0)
            self.assertTrue(os.pread(fd, len(self.image), 0) == self.image)

    def test_bios_refusal_is_not_clean(self):
        with self.assertRaisesRegex(RuntimeError, 'expected clean resident exit 33, got 35'):
            with _guest(self.image, False) as uart:
                end = time.monotonic() + machine.TIMEOUT
                self.assertEqual(machine._receive(uart, len(BANNER), end), BANNER)
                machine._send(uart, bytes(8), end)  # zero session nonce
                machine._end(uart, end)

    def test_preamble_bound(self):
        uart, peer = socket.socketpair()
        with uart, peer:
            peer.sendall(b'!' * (PREAMBLE_LIMIT + 1) + BANNER)
            with self.assertRaisesRegex(RuntimeError, 'oversized firmware'):
                Wire(uart, True)

    def exercise(self, uefi):
        # Only public constants. No service, account files, guest paths or tenant input.
        first = _packet(0, b'\x01\x01', 40)
        rounds = [
            ({2: first}, [(2, (3, 42, 1, 6))]),
            ({2: first, 11: _packet(4, b'\x02')},
             [(11, (3, 255, 5, 4)), (2, (0, 0, 1, 6))]),
            ({2: _packet(1, b'\x01\x01', 40), 11: _packet(5, b'\x01', cancel=True)},
             [(11, (1, 0, 6, 4)), (2, (3, 42, 2, 4))]),
            ({2: _packet(2, b'\xff'), 11: _packet(6, b'\x01', 254)},
             [(11, (3, 255, 7, 3)), (2, (2, 0, 3, 3))]),
            ({2: _packet(3, b'\x02')}, [(2, (3, 255, 4, 2))]),
        ]
        with _guest(self.image, uefi) as uart, machine.predictor() as model:
            wire = Wire(uart, uefi)
            ledger = {2: (0, 8), 11: (4, 5)}
            vm = machine.Machine(wire, model, initial(ledger), review_for(ledger))
            for packets, expected in rounds:
                self.assertEqual(list(vm.batch(packets).items()), expected)
            self.assertEqual(vm.count, 8)
            vm.finish()  # Requires predicted DONE and EOF from both ends.
        self.assertEqual((wire.sent, wire.received), (313, 372))
        firmware = 'OVMF' if uefi else 'SeaBIOS'
        print(f'{firmware}: {wire.preamble} prefix bytes, {len(rounds)} rounds, {vm.count} replies, '
              f'{wire.sent} to guest, {wire.received} from guest, DONE, exit 33', flush=True)

    def test_bios(self):
        self.exercise(False)

    def test_uefi(self):
        before = VARS.read_bytes()
        self.exercise(True)
        self.assertTrue(VARS.read_bytes() == before)


if __name__ == '__main__':
    unittest.main(verbosity=2)
