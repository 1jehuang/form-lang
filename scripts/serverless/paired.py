"""Boot two bounded bytecode invocations, never arbitrary native payloads."""
from argparse import ArgumentParser
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def encode(arg, program, gas):
    if not (0 <= arg < 256 and 0 <= gas <= 256 and len(program) <= 256):
        raise ValueError('invalid invocation bounds')
    return struct.pack('<259Q', arg, len(program), gas, *program.ljust(256, b'\0'))


def boot(image, first, second):
    # Patch only the two fixed-size private data slots. They are initialized
    # RAM inside the ELF, never assembler source or executable machine code.
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        sections = subprocess.check_output(['objdump', '-h', image], text=True)
        addr, off, size = [(int(f[3], 16), int(f[5], 16), int(f[2], 16))
                           for line in sections.splitlines() if len(f := line.split()) >= 6
                           and f[1] == '.data'][0]
        syms = subprocess.check_output(['nm', image], text=True).splitlines()
        blob = bytearray(image.read_bytes())
        for name, job in [('dataA', first), ('dataB', second)]:
            sym, = [int(row.split()[0], 16) for row in syms if row.endswith(' ' + name)]
            pos = sym - addr
            if sym % 4096 or not 0 <= pos <= size - 8192:
                raise ValueError('invalid data slot layout')
            blob[off + pos:off + pos + 259 * 8] = encode(*job)
        elf = d / 'jobs.elf'
        elf.write_bytes(blob)
        q = subprocess.run(['qemu-system-x86_64', '-nodefaults', '-display', 'none',
                            '-accel', 'tcg', '-m', '32M', '-monitor', 'none', '-serial', 'stdio',
                            '-nic', 'none', '-no-reboot', '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
                            '-kernel', elf], timeout=10, stdout=subprocess.PIPE, text=True)
        lines = q.stdout.splitlines()
        if q.returncode != 33 or len(lines) != 3 or lines[2] != 'FORM BOOT DONE':
            raise RuntimeError(f'incomplete guest execution: {q.returncode} {lines}')
        results = []
        for i, line in enumerate(lines[:2]):
            slot, ok, value = [int(word, 16) for word in line.split()]
            if slot != 0x201000 + 4096*i or ok not in (0, 1) or not 0 <= value <= 255 or (not ok and value):
                raise RuntimeError('bad response')
            results.append(value if ok else None)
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
