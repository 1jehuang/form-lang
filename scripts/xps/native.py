"""Actual Linux CPU checks. EFI calls in this harness are test doubles."""
import ctypes as c
import itertools
import json
import os
from pathlib import Path
import random
import re
import struct


HERE = Path(__file__).resolve().parent
U64 = c.c_uint64
ERR = 1 << 63
INVALID = (1 << 64) - 1
BANNER = b'FORM UEFI v1 cpu rows stride pages: '


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rejected_at(output, source, name):
    """Accept only the exact failed theorem, with or without its source location."""
    location = rb'(?:' + re.escape(os.fsencode(source)) + rb':[1-9][0-9]*: )?'
    error = re.escape(f'declaration {name} failed type checking'.encode())
    return any(re.fullmatch(location + error, line) for line in output.splitlines())


class Span(c.Structure):
    _fields_ = [('first', U64), ('pages', U64)]


class Call(c.Structure):
    _fields_ = [(x, U64) for x in ('size', 'stride', 'version', 'map_status',
                                  'print_status', 'maps', 'prints', 'fault')]
    _fields_.append(('text', c.c_char * 128))


def host():
    ref = json.loads((HERE.parents[1] / 'config/service-platform-v1.json').read_text())['reference']
    dmi = {n: (Path('/sys/class/dmi/id') / n).read_text().strip()
           for n in ('sys_vendor', 'product_name', 'bios_vendor', 'bios_version')}
    for n in ('sys_vendor', 'product_name', 'bios_vendor'):
        require(dmi[n] == ref['dmi'][n], 'unexpected ' + n)
    require(Path('/sys/firmware/efi/fw_platform_size').read_text().strip() == '64',
            'expected a 64-bit UEFI host')
    cpus = [dict(tuple(v.strip() for v in line.split(':', 1)) for line in block.splitlines()
                 if ':' in line) for block in Path('/proc/cpuinfo').read_text().strip().split('\n\n')]
    for cpu in cpus:
        for n in ('vendor_id', 'model name', 'cpu family', 'model', 'stepping'):
            require(cpu[n] == ref['processor'][n], 'unexpected ' + n)
    require({int(cpu['processor']) for cpu in cpus} == set(range(16)), 'unexpected CPU set')
    # Record drift. Never require firmware downgrades or disabling protections.
    dmi['microcode'] = sorted({cpu['microcode'] for cpu in cpus})
    dmi['cpu'] = ref['processor']['model name']
    return dmi


def host_rows():
    # Linux's x86 firmware intervals have INCLUSIVE ends. This normalization
    # does NOT recover original EFI types or attributes. System RAM may
    # already be in use by the running OS. Never access the named memory.
    records = []
    for entry in Path('/sys/firmware/memmap').iterdir():
        lo, hi = [int((entry / k).read_text(), 0) for k in ('start', 'end')]
        require(0 <= lo <= hi < 2**64 and lo % 4096 == (hi + 1) % 4096 == 0,
                'unsupported Linux firmware interval')
        ram = (entry / 'type').read_text().strip() == 'System RAM'
        records.append((7 if ram else 0, lo, (hi + 1 - lo) // 4096, 0))
    require(0 < len(records) <= 1024, 'unsupported firmware map count')
    return sorted(records, key=lambda r: r[1])


def pack(rows, stride):
    # Nonzero padding, ignored VirtualStart, and extension bytes.
    return b''.join(struct.pack('<IIQQQQ', kind, 0xcccccccc, start, INVALID, pages, attr)
                    + b'\xa5' * (stride - 40) for kind, start, pages, attr in rows)


def reference(rows):
    """Independent byte intervals. Sort to detect overlap, not an inner scan."""
    last = total = 0
    first = None
    for kind, start, count, attr in sorted(rows, key=lambda r: r[1]):
        end = start + 4096 * count
        if start % 4096 or end > 2**64 or end <= start or start < last:
            return INVALID
        last = end
        lo, hi = max(start, 2**20), min(end, 2**32)
        if kind == 7 and not attr & ERR and lo < hi:
            if first is None:
                first = lo // 4096
            total += (hi - lo) // 4096
    return total << 32 | (first or 0)


class Probe:
    def __init__(self, temp, text):
        lib = c.CDLL(str(temp / 'twin.so'))
        fixture = c.CDLL(str(temp / 'fixture.so'))
        fixture.fixture_entry.restype = c.c_void_p
        self.exercise = fixture.exercise
        self.exercise.restype = U64
        self.exercise.argtypes = [c.POINTER(Call), c.c_void_p, c.c_size_t, c.c_uint]
        self.page = lib.form_page
        self.page.restype, self.page.argtypes = Span, [U64] * 4
        self.summary = lib.mapSummary
        self.summary.restype, self.summary.argtypes = U64, [c.c_void_p, U64, U64, U64]
        self.signature = lib.cpuSignature
        self.signature.restype, self.signature.argtypes = U64, []
        self.entry = c.cast(lib.efi_main, c.c_void_p).value
        require(fixture.fixture_entry() == self.entry, 'different fixture and loaded entry addresses')
        self.text = text
        self.check_text()
        self.calls = 0

    def check_text(self):
        require(c.string_at(self.entry, len(self.text)) == self.text,
                'loaded ELF text differs from EFI text')

    def call(self, data, *, stride=48, size=None, version=1, change=0, read=0, output=0,
             result=0, total=None):
        t = Call(len(data) if size is None else size, stride, version, read, output)
        status = self.exercise(c.byref(t), data, len(data), change)
        require((status, t.maps, t.prints, t.fault) == (result, int(not change), int(total is not None), 0),
                f'wrong call trace: {change=} {status=:#x} maps={t.maps} prints={t.prints} fault={t.fault}')
        msg = b'' if total is None else BANNER + (
            f'{self.signature()} {t.size // stride} {stride} {total}\r\n').encode()
        require(t.text == msg, f'unexpected firmware message: {t.text!r} vs {msg!r}')
        self.calls += 1

    def snapshot(self, rows, stride=48):
        data = pack(rows, stride)
        expected = reference(rows)
        buffer = c.create_string_buffer(data)
        actual = self.summary(buffer, len(data), stride, 1)
        require(actual == expected and buffer.raw == data + b'\0',
                f'map mismatch: {len(rows)} records {stride=}')
        if expected == INVALID:
            self.call(data, stride=stride, result=ERR + 33)
        else:
            self.call(data, stride=stride, total=expected >> 32)
        return actual

    def controls(self):
        row = (7, 256 * 4096, 2, 0)
        data = pack([row], 48)
        for change in range(1, 16):
            self.call(data, change=change, result=ERR + (3 if change in (10, 11) else 2))
        for err in (ERR + 5, ERR + 7, 1):
            self.call(data, read=err, result=err)
            self.call(data, output=err, result=err, total=2)
        for kwargs in [{'size': size} for size in (0, 39, 47, 49, 65537, INVALID)] + [
                {'stride': x} for x in (0, 32, 41, 56, INVALID)] + [{'version': 0}, {'version': 2}]:
            self.call(data, **kwargs, result=ERR + 33)
        for ptr in (None, 1, 2**64 - 40):
            require(self.summary(ptr, 48, 48, 1) == INVALID, 'accepted null, unaligned or wrapping map')
        for bad in [(7, 43, 1, 0), (7, 0, 0, 0), (7, 2**64 - 4096, 2, 0),
                    (6, row[1], 1, ERR), (7, row[1] + 4096, 4, 0), (0, 0, 512, 0), row]:
            self.snapshot([row, bad])
            self.snapshot([bad, row])
        self.snapshot([(7, 2**64 - 4096, 1, 0)])
        self.snapshot([(7, 0, 2**52, 0)])
        self.snapshot([(7, 2**20, 10, ERR), (0, 0, 256, 0)])
        self.snapshot([(7, 0, 256, 0), row, (7, 258 * 4096, 2, 0)])
        many = [(7, n * 4096, 1, 0) for n in range(1025)]
        self.snapshot(many[1:], 64)  # exactly 1024 rows and 65536 bytes
        self.call(pack(many, 48), result=ERR + 33)
        rng = random.Random(388)
        for _ in range(96):
            rows = []
            p = rng.choice([0, 255, 1048550])
            for _ in range(rng.randrange(1, 45)):
                n = rng.randrange(1, 17)
                rows.append((rng.choice([0, 7, 7, 10, 2**32-1]), p * 4096, n, rng.getrandbits(64)))
                p += n + rng.randrange(0, 3)
            rng.shuffle(rows)
            self.snapshot(rows, rng.choice([40, 48, 56, 64]))

    def per_cpu(self, rows):
        count = 0
        words = set()
        original = os.sched_getaffinity(0)
        require(original == set(range(16)), 'must have access to the 16 logical CPUs')
        try:
            for cpu in sorted(original):
                os.sched_setaffinity(0, {cpu})
                require(os.sched_getaffinity(0) == {cpu} and self.signature() == 0xc06c2,
                        'unexpected XPS signature or CPU placement')
                for kind, runtime, start, size in itertools.product(
                        [0, 6, 7, 8, 2**32 - 1], [0, 1],
                        [0, 1, 255, 256, 300, 2**20 - 1, 2**20, 2**52 - 1], [1, 2, 256, 2**52]):
                    pages = min(size, 2**52 - start)
                    span = self.page(kind, runtime, start, pages)
                    word = reference([(kind, start * 4096, pages, runtime * ERR)])
                    require((span.first, span.pages) == (word & 0xffffffff, word >> 32),
                            'native page run differed from the byte reference')
                    count += 1
                words.add(self.snapshot(rows, 40))
                words.add(self.snapshot(rows[::-1], 48))
                words.add(self.snapshot(rows, 64))
        finally:
            os.sched_setaffinity(0, original)
        require(len(words) == 1, 'different native words across CPUs or descriptor layouts')
        return count, words.pop()


def check(temp, text):
    machine, rows = host(), host_rows()
    require(reference(rows) not in (INVALID, 0), 'no usable XPS firmware evidence')
    probe = Probe(temp, text)
    probe.controls()
    count, word = probe.per_cpu(rows)
    probe.check_text()
    require(host() == machine and host_rows() == rows, 'XPS inventory changed during test')
    report = dict(machine=machine, cpuid=probe.signature(), logical_cpus=16, page_tests=count,
                  fixture_entries=probe.calls, linux_intervals=len(rows), normalized_low_pages=word >> 32)
    return report, rows, word
