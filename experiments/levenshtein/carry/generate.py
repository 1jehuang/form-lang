"""Specialize the Lean emitter's three- and four-stream handoffs in scratch."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from adaptive.normalized import normalized

root = Path(sys.argv[1])
source = normalized((root / 'native.s').read_text())
(root / 'normalized.s').write_text(source)
asm = ['.intel_syntax noprefix', '.text']
header = ['static vector<pair<string, Kernel>> variants() {',
          '  vector<pair<string, Kernel>> runs{{"native", nativeCode}};']


def specialize(kind, stage, pack, fold, tag):
    name = f'{kind}_{stage}'
    n = 3 if kind == 'triple' else 4
    body = source.split(f'.globl {name}\n')[1].split('.p2align')[0]
    stride = {'': 64, 'pos': 32, 'neg': 32, 'narrow': 16}[pack]
    if pack:
        # Use one bit at each end of a 64-bit lane. Interior bits are ignored.
        lo, hi = (6, 5) if pack == 'pos' else (5, 6)
        low, high = (14, 13) if pack == 'pos' else (13, 14)
        tmp, other = (7, 8) if n == 3 else (2, 4)
        if stage != 'first':
            body = body.replace('vpsrlq ymm14, ymm15, 63', 'vpsrlq ymm15, ymm15, 63')
            loads = 'vmovdqu ymm14, [rcx]\nvmovdqu ymm13, [rcx+32]'
            assert body.count(loads) == n
            load = 'vpmovsxdq' if stride == 16 else 'vmovdqu'
            body = body.replace(loads, f'{load} ymm{high}, [rcx]\n'
                                f'vpand ymm{low}, ymm{high}, ymm15\n'
                                f'vpsrlq ymm{high}, ymm{high}, 63')
        if stage != 'next_last':
            stores = (f'vpsrlq ymm{tmp}, ymm6, 63\nvpsrlq ymm{other}, ymm5, 63\n'
                      f'vmovdqu [rcx], ymm{tmp}\nvmovdqu [rcx+32], ymm{other}')
            assert body.count(stores) == n
            encode = (f'vpsrlq ymm{tmp}, ymm{lo}, 63\n'
                      f'vpblendd ymm{tmp}, ymm{tmp}, ymm{hi}, 170\n')
            if stride == 16:
                # Saturation preserves both 0/1 and the sign of the high dword.
                # Pack duplicates each 128-bit half. Keep qwords 0 and 2.
                encode += (f'vpackssdw ymm{tmp}, ymm{tmp}, ymm{tmp}\n'
                           f'vpermq ymm{tmp}, ymm{tmp}, 216\n'
                           f'vmovdqu [rcx], xmm{tmp}')
            else:
                encode += f'vmovdqu [rcx], ymm{tmp}'
            body = body.replace(stores, encode)
    step = 'lea rcx, [rcx+64]'
    assert body.count(step) == n
    if fold:
        chunks = body.split(step)
        for i in range(n):
            chunks[i] = chunks[i].replace('[rcx+32]', f'[rcx+{i*stride+32}]').replace(
                '[rcx]', f'[rcx+{i*stride}]')
        body = ''.join(chunks[:-1]) + f'lea rcx, [rcx+{n*stride}]' + chunks[-1]
    else:
        body = body.replace(step, f'lea rcx, [rcx+{stride}]')
    symbol = f'{tag}_{name}'
    asm.extend(['.p2align 5', f'.globl {symbol}', body.replace(name, symbol)])
    header.insert(0, f'extern "C" {kind.title()} {symbol};')
    return symbol


for pack in ('', 'pos', 'neg', 'narrow'):
    for fold in (False, True):
        tag = (pack or 'full') + ('_fold' if fold else '')
        header.append(f'  runs.emplace_back("{tag}", nativeCode);')
        for kind in ('triple', 'quad'):
            for i, stage in enumerate(('first', 'next', 'next_last'), 1):
                entry = specialize(kind, stage, pack, fold, tag)
                header.append(f'  runs.back().second.{kind}[{i}] = {entry};')
header.extend(['  return runs;', '}'])
(root / 'variants.hpp').write_text('\n'.join(header) + '\n')
(root / 'variants.s').write_text('\n'.join(asm) + '\n')
