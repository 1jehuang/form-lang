# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Benchmark block boundary state representations against the Lean emitter."""
import os
from pathlib import Path
import re
from statistics import median
from subprocess import check_output, run
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from search import build_variants, HERE, ROOT
from adaptive.normalized import normalized


def rewrite(source, mode):
    text = source.split('# fused kernels', 1)[0]
    loads = 'vmovdqu ymm14, [rcx]\nvmovdqu ymm13, [rcx+32]'
    stores = (r'vpsrlq (ymm\d+), ymm6, 63\nvpsrlq (ymm\d+), ymm5, 63\n'
              r'vmovdqu \[rcx\], \1\nvmovdqu \[rcx\+32\], \2')
    if mode.startswith('raw'):
        read = loads
        shifts, saves = [], []
        for bit, src, tmp, dst, address in [('a', 'ymm6', r'\1', 'ymm14', '[rcx]'),
                                            ('b', 'ymm5', r'\2', 'ymm13', '[rcx+32]')]:
            if bit in mode[3:]:
                read += f'\nvpsrlq {dst}, {dst}, 63'
            else:
                shifts.append(f'vpsrlq {tmp}, {src}, 63')
                src = tmp
            saves.append(f'vmovdqu {address}, {src}')
        write = '\n'.join(shifts + saves)
    else:
        # Carry from bit 63 of A = !PH and B = MH. Keep one at bit 63,
        # put the other at bit 0. Bits 1..62 never enter the recurrence.
        lo, hi = (6, 5) if mode == 'ab' else (5, 6)
        text = text.replace('vpsrlq ymm14, ymm15, 63', 'vpsrlq ymm15, ymm15, 63')
        if mode == 'ab':
            read = 'vmovdqu ymm13, [rcx]\nvpand ymm14, ymm13, ymm15\nvpsrlq ymm13, ymm13, 63'
        else:
            read = 'vmovdqu ymm13, [rcx]\nvpsrlq ymm14, ymm13, 63\nvpand ymm13, ymm13, ymm15'
        write = (fr'vpsrlq \1, ymm{lo}, 63\nvpblendd \1, \1, ymm{hi}, 170\n'
                 r'vmovdqu [rcx], \1')
        text = text.replace('lea rcx, [rcx+64]', 'lea rcx, [rcx+32]')
    text, count = re.subn(stores, write, text)
    if count != 20 or text.count(loads) != 20:
        raise ValueError('unexpected block carry layout')
    return text.replace(loads, read)


def race(d, paths, modes):
    run(['lake', 'env', 'lean', '--run', HERE/'Emit.lean', d], cwd=ROOT, check=True)
    source = normalized((d/'native.s').read_text())
    # Keep fused dispatch on both sides. Group 99 requests timing, not PMU.
    build_variants(d, [source if m == 'baseline' else rewrite(source, m) for m in modes], counters=True)
    ids = list(range(len(modes)))
    order = (ids + ids[::-1]) * 4
    for path in paths:
        commands = ''.join(f'{i} {group}\n' for group in (99, 0) for i in order)
        output = check_output([d/'sweep', path], input=commands, text=True)
        header, *rows = output.splitlines()
        print(path, header)
        samples = [[] for _ in modes]
        cycles = [[] for _ in modes]
        for i, row, counts in zip(order, rows[:len(order)], rows[len(order):], strict=True):
            samples[i].append(float(row.split()[4]))
            cycles[i].append(float(counts.split()[0].removeprefix('cycles=')))
        for mode, values, ticks in zip(modes, samples, cycles):
            print(mode, median(values), median(ticks), values, ticks, flush=True)


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + ':' + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.environ['JCODE_SCRATCH_DIR']) as d:
        race(Path(d), sys.argv[1:], ['baseline', 'rawab', 'rawa', 'rawb', 'ab', 'ba'])
        race(Path(d), sys.argv[1:], ['rawab', 'baseline'])
