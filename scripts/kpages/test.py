"""Run the public checker on independent copies, never modify the supplied image."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = 'page tables differ from KpPinned'
PIN = 'unrecognized ELF envelope'
NX = 1 << 63


def run(path, name, image, reason=None):
    path.write_bytes(image)
    r = subprocess.run([sys.executable, HERE / 'check.py', path],
                       capture_output=True, text=True)
    if reason is None:
        good = r.returncode == 0 and 'PASS:' in r.stdout
    else:
        good = r.returncode == 1 and f'FAIL: {reason}' in r.stderr
    if not good:
        raise RuntimeError(f'{name}: {r.returncode} {r.stdout} {r.stderr}')
    print(f'{name}: {reason or "accepted"}')


def main(src):
    original = src.read_bytes()
    with tempfile.TemporaryDirectory(dir=HERE) as d:
        path = Path(d) / 'candidate.elf'
        run(path, 'baseline', original)
        # Exercise the checker (Form filters + compiled formcheck) independently. The public envelope pin
        # would otherwise mask every executable and token mutation here.
        for off in (0x135e, 0x1367, 0x1376, 0x137c, 0x1380, 0x1382,
                    0x1015, 0x1059, 0x1061, 0x106b, 0x1072, 0x1078, 0x107c,
                    0x2098, 0x209d, 0x20a0, 0x20a8, 0x20aa, 0x111c, 0x1121,
                    0x133b, 0x1342, 0x1345, 0x1349, 0x1351, 0x1358,
                    0x107e, 0x108a, 0x108f, 0x109a, 0x10a9, 0x10af, 0x10b8, 0x10c5,
                    0x112c, 0x113c, 0x20ae, 0x20b1, 0x3208, 0x380b, 0x381f,
                    0x1226, 0x123f, 0x1247, 0x1268, 0x127b, 0x128d, 0x129b, 0x12b4,
                    0x12bf, 0x12cc, 0x12f8, 0x1303,
                    0x1311, 0x1318, 0x131c, 0x1320, 0x1322, 0x132a, 0x1330, 0x1333,
                    0x1640, 0x19050, 0x1cb0, 0x1690, 0x19a0, 0x18000,
                    0x18310, 0x18620, 0x18930, 0xa000, 0x14000, 0xa010, 0x14010):
            mutant = bytearray(original)
            mutant[off] ^= 1
            result = subprocess.run([sys.executable, HERE / 'check_noenv.py', '/dev/stdin'],
                                    input=mutant, cwd=HERE.parents[1], capture_output=True)
            # The Form receipt-span check (check.py) runs before formcheck and may reject first.
            if result.returncode != 1 or not any(m in result.stderr for m in (
                    b'FAIL: paired dispatcher initialization or executable bytes',
                    b'FAIL: invalid paired reporting slice')):
                raise RuntimeError(f'certificate mutation at {off:#x}: {result.stderr!r}')
        print('6 restore, 20 TSS/resume, 15 IDT, 12 interrupt, 8 call-site, 9 executable and 4 slot/peer mutations rejected by check_noenv')
        patched = bytearray(original)
        for off in (0x8000, 0x12000):
            patched[off:off+2072] = bytes(range(256))*8 + bytes(24)
        run(path, 'both inputs changed', patched)
        # An accepting --service-wire job (tb is the sentinel 0,1,1,2), so the
        # Form KPagesService filter runs end to end and must agree with legacy.
        job = bytearray(original)
        job[0x8000:0x8818] = struct.pack('<259Q', 7, 2, 2, 1, 1, *[0]*254)
        job[0x12000:0x12818] = struct.pack('<259Q', 0, 1, 1, 2, *[0]*255)
        path.write_bytes(job)
        r = subprocess.run([sys.executable, HERE / 'check.py', '--service-wire', path], capture_output=True)
        if r.returncode or not r.stdout:
            raise RuntimeError(f'service-wire job: {r.returncode} {r.stderr!r}')
        print(f'service-wire job: accepted, {len(r.stdout)} bytes, Form = legacy')
        for name, off, word in [
            ('A data aliases B', 0x7008, NX | 0x111007),
            ('B stack aliases A', 0x11020, NX | 0x108007),
            ('A executable peer alias in guard', 0x7018, 0x111005),
            ('B writable shared text', 0x11000, 0x200007),
            ('A executable stack', 0x7020, 0x108007),
            ('A quota metadata exposed', 0x6018, NX | 0x600087),
            ('B quota CUR exposed', 0x10010, NX | 0x400087),
            ('A supervisor huge page user bit', 0x6000, 0x87),
            ('B PDPT huge page', 0xf000, 0x87),
            ('A redirected PML4', 0x4000, 0x10e007),
            ('B extra last PML4 slot', 0xeff8, 0x104007),
            ('B last PTE high bit', 0x11ff8, NX),
            ('A job selects B', 0xa008, 0x10d000),
            ('B job selects A', 0x14008, 0x103000),
        ]:
            mutant = bytearray(original)
            struct.pack_into('<Q', mutant, off, word)
            run(path, name, mutant, LEAN)
        for name, off in [('PT_LOAD paddr', 96), ('boot CR3', 0x1023),
                          ('EFER NXE', 0x1032), ('job data pointer', 0xa018)]:
            mutant = bytearray(original)
            mutant[off] ^= 8
            run(path, name, mutant, PIN)
        run(path, 'truncated', original[:-1], 'wrong paired ELF size')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
