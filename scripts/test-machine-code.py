#!/usr/bin/env python3
"""Exercise machine admission on native outputs without executing mutants."""
import os
from pathlib import Path
import subprocess
import tempfile


def check(jobs, reject=False):
    args = [str(x) for job in jobs for x in job]
    result = subprocess.run(['lean', '--run', 'scripts/MachineCode.lean', *args],
                            capture_output=True, text=True, timeout=90,
                            env=dict(os.environ, LEAN_PATH=str(Path('.lake/build/lib/lean').resolve())))
    if reject:
        error = f'uncaught exception: machine verification refused: {args[1]} → {args[2]}\n'
        if (result.returncode, result.stdout, result.stderr) != (1, '', error):
            raise AssertionError(result)
    else:
        lines = result.stdout.splitlines()
        if (result.returncode or result.stderr or len(lines) != len(jobs) or
                any(not line.startswith(f'checked {job[2]}: ') for line, job in zip(lines, jobs))):
            raise AssertionError(result)


def trials(d):
    def emit(src, ext, *options):
        dst = d / f'{src.stem}.{ext}'
        subprocess.run(['./form', *options, src, dst], check=True, timeout=120,
                       stdout=subprocess.DEVNULL)
        return dst

    def pair(src, mode='rv64', flags=('--unverified',)):
        return (mode, emit(src, 'rows', *flags, '--kind', 'form'),
                emit(src, 'elf', *flags, '--kind', 'elf'))

    def scalar(name, text):
        src = d / f'{name}.form'
        src.write_text(text)
        rv = pair(src)
        obj = emit(src, 'o', '--unverified', '--object', name, '--base', '4096', '--return', '1,2')
        return rv, ('sysv', rv[1], obj, name, '4096', '1,2')

    rv, reg = scalar('calc', 'registers a b c\nif a == 0 goto done\nb = b + c\ndone:\nc = 9\n')
    wide, stack = scalar('wide', ''.join(f'S L {i} {i}\n' for i in range(6, 27)) + 'P 1 2 26\n')
    # Pin r19 to RAX with no use of r16. Its old RBX slot goes to r6
    # before the vacant homes of r17/r18, irrespective of the code order.
    rot = d / 'rot.form'
    rot.write_text(''.join(f'S L {i} {i}\n' for i in [0, 1, 2, 3, 4, 5, 6, 19]) + 'P 1 2 19\n')
    swap = ('sysv', emit(rot, 'rows', '--unverified', '--kind', 'form'),
            emit(rot, 'o', '--unverified', '--object', 'rot', '--return', '19'), 'rot', '0', '19')
    copy = pair(Path('FormLang/ReflectedCopy.form'), flags=())
    vector = pair(Path('examples/simd.form'), 'vector')
    # Argument three is the runtime memory base, not a virtual register.
    src = d / 'arena.form'
    src.write_text('S R 1 0 P 0 0 1\n')
    rows = emit(src, 'rows', '--unverified', '--kind', 'form')
    def with_base(base):
        dst = emit(src, f'{base}.o', '--unverified', '--object', 'arena',
                   '--base', base, '--return', '1,0')
        return ('sysv', rows, dst, 'arena', base, '1,0')
    live, fixed = with_base('arg3'), with_base('4096')
    if live[2].read_bytes()[74:77] != bytes.fromhex('49 89 d7'):
        raise AssertionError('expected MOV R15,RDX after the saves')
    code = reg[2].read_bytes()
    if (code[64], stack[2].read_bytes()[64]) != (0x53, 0x31):
        raise AssertionError('expected register and stack prologues')
    # Rebuild from the compiler sources first. Each shipped ELF must be both
    # identical to the fresh file and admitted against its separate ISA image.
    stages = []
    for src, seed in [('native', 'native'), ('pipeline', 'seed'), ('stage1', None)]:
        mode, rows, image = pair(Path(f'bootstrap/{src}.form'))
        if seed:
            pinned = Path(f'bootstrap/{seed}.elf')
            if pinned.read_bytes() != image.read_bytes():
                raise AssertionError(f'{src} did not reproduce {pinned}')
            image = pinned
        stages.append((mode, rows, image))
    clean = [rv, reg, wide, stack, swap, copy, vector, live, fixed, *stages]
    # Inline scalar rows include subwords, which RV64 cannot lower.
    widths = []
    spill = ''.join(f'S L {i} {i}\n' for i in range(6, 27))
    for name, pressure, prologue in [('fullreg', '', 0x53), ('fullspill', spill, 0x31)]:
        src = d / f'{name}.form'
        src.write_text(pressure + """A 16
0 1 18446744073709551615 0
1 1 1 2
2 2 1 2
3 1 1 0
4 2 2 0
5 0 0 0
8 1 1 0
9 2 2 0
8 1 1 1
9 2 2 1
8 1 1 2
9 2 2 2
6 1 1 12
6 2 0 3
7 1 14 0
7 0 1 0
""")
        rows = emit(src, 'rows', '--unverified', '--kind', 'form')
        obj = emit(src, 'o', '--unverified', '--object', name, '--base', '4096', '--return', '1,2')
        if obj.read_bytes()[64] != prologue:
            raise AssertionError(f'unexpected {name} allocation')
        widths.append(('sysv', rows, obj, name, '4096', '1,2'))
    clean.extend(widths)
    check(clean)

    def flip(job, offset, field=2):
        data = bytearray(job[field].read_bytes())
        data[offset] ^= 1
        dst = d / f'{job[field].name}.{offset}'
        dst.write_bytes(data)
        return (*job[:field], dst, *job[field+1:])

    faults = [flip(stages[0], -8), flip(stages[1], -12), flip(stages[2], -8, 1),
              flip(rv, 18), flip(copy, 24),  # ELF machine and entry
              flip(rv, -8), flip(vector, -8),  # payload before ecall
              flip(rv, -16, 1), flip(vector, 0, 1),  # scalar literal and vector opcode
              flip(reg, 18), flip(stack, 64),
              flip(live, 76), flip(live, 75), (*live[:4], '4096', live[5]),
              (*fixed[:4], 'arg3', fixed[5]), (*live[:5], '1,2'),
              flip(swap, swap[2].read_bytes().index(b'\x48\xbb\x06', 64)),  # wrong r6 home
              flip(reg, code.index(b'\x0f\x84', 64) + 2),  # conditional displacement
              flip(reg, code.index(b'\x48\x89\xf0', 64) + 2),  # return move
              (*reg[:5], '2,1'), (*reg[:4], '4097', reg[5]), (*reg[:3], 'other', *reg[4:])]
    for job in widths:
        # Change byte to halfword independently in valid rows and MOVZX.
        faults.extend([flip(job, -10 * 32 + 24, 1), flip(job, -9 * 32 + 24, 1),
                       flip(job, job[2].read_bytes().index(b'\x0f\xb6', 64) + 1)])
    for fault in faults:
        check([fault], reject=True)
    print(f'PASS: {len(clean)} machine controls, {len(faults)} exact refusals')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        trials(Path(tmp))
