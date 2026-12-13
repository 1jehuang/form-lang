"""Generate AVX2 vertical sweeps, and instrument scratch copies of both drivers."""
from pathlib import Path
import os

scratch = Path(os.environ['JCODE_SCRATCH_DIR']) / 'levopt/fusion'
scratch.mkdir(parents=True, exist_ok=True)
os.chdir(scratch)
root = Path('pinned')
asm = ['.intel_syntax noprefix', '.text']
header = ['using Vertical = void(const char*, const char*, const Profile*, Delta*, Delta*);']


def sweep(n, first, last):
    name = f'vertical_{n}_{first}_{last}'
    header.append(f'extern "C" Vertical {name};')
    emit = asm.append
    emit(f'.p2align 5\n.globl {name}\n{name}:')
    for b in range(n):
        p, m = f'ymm{2*b}', f'ymm{2*b+1}'
        emit(f'vpcmpeqd {p},{p},{p}')
        emit(f'vpxor {m},{m},{m}')
    emit(f'cmp rdi,rsi\nje .Lend_{name}\n.p2align 5\n.Lloop_{name}:')
    emit('movzx eax,byte ptr [rdi]\ninc rdi\nshl eax,5')
    if not first:
        emit('vmovdqa ymm14,[rcx]\nvmovdqa ymm13,[rcx+32]')
    for b in range(n):
        # Same complemented Ph representation as lev_next. Reuse the two
        # incoming carry registers once both shifted deltas consume them.
        p, m = f'ymm{2*b}', f'ymm{2*b+1}'
        incoming = b or not first
        outgoing = b+1 < n or not last
        emit(f'vmovdqa ymm10,[rdx+rax+{8192*b}]')
        emit(f'vpor ymm11,ymm10,{m}')
        if incoming:
            emit('vpor ymm10,ymm10,ymm13')
        emit(f'vpand ymm15,ymm10,{p}')
        emit(f'vpor ymm10,ymm10,{p}')
        emit(f'vpaddq ymm12,ymm15,{p}')
        emit('vpor ymm10,ymm10,ymm12')
        emit(f'vpandn ymm12,ymm12,{p}')
        emit(f'vpandn ymm10,{m},ymm10')
        emit('vpor ymm15,ymm15,ymm12')
        emit(f'vpaddq {m},ymm10,ymm10')
        emit(f'vpaddq {p},ymm15,ymm15')
        if incoming:
            emit(f'vpor {m},{m},ymm14')
            emit(f'vpor {p},{p},ymm13')
        if outgoing:
            emit('vpsrlq ymm14,ymm10,63\nvpsrlq ymm13,ymm15,63')
        emit(f'vpandn {p},{p},ymm11')
        emit(f'vpandn {p},{p},{m}')
        emit(f'vpandn {m},{m},ymm11')
    if not last:
        emit('vmovdqa [rcx],ymm14\nvmovdqa [rcx+32],ymm13')
    if not first or not last:
        emit('add rcx,64')
    emit(f'cmp rdi,rsi\njne .Lloop_{name}\n.Lend_{name}:')
    for b in range(n*2):
        emit(f'vmovdqa [r8+{32*b}],ymm{b}')
    emit('vzeroupper\nret')
    return name


rows = []
for depth in range(1, 6):
    names = [sweep(depth, f, l) for f in range(2) for l in range(2)]
    rows.append('{' + ','.join(names) + '}')
header.append('Vertical* vertical[5][4] = {' + ',\n'.join(rows) + '};')
header.append('int fusion_depth;')
Path('vertical.s').write_text('\n'.join(asm)+'\n')
Path('vertical.hpp').write_text('\n'.join(header)+'\n')


def hook(cyclic):
    txt = 'text[t]' if cyclic else 'w[j+t].data()'
    buf = 'carry' if cyclic else 'carry.data()'
    length = 'len' if cyclic else 'w[j].size()'
    mask = '(~Word(0) >> (b+r+1 == blocks ? blocks*64-len : 0))' if cyclic else 'mask[b+r][k]'
    return f'''if (fusion_depth && (fusion_depth > 0 || streams == 1) && blocks >= 2) {{
      for (size_t t=0; t<streams; ++t) {{
        auto q = {txt};
        for (size_t b=0; b<blocks;) {{
          Delta d[5];
          auto n = min(size_t(abs(fusion_depth)), blocks-b);
          vertical[n-1][2*(b==0)+(b+n==blocks)](q,q+{length},&profiles[b],{buf},d);
          for (size_t r=0; r<n; ++r) for (size_t k=0; k<4; ++k) {{
            Word bits = {mask};
            score[t][k] += popcount(d[r].pos[k]&bits)-popcount(d[r].neg[k]&bits);
          }}
          b += n;
        }}
      }}
    }} else '''


# Use separate namespaces so the timed control has no extra dispatcher.
bench = (root / 'bench.cpp').read_text().split('int main(')[0]
include = '#include "symmetry/cyclic.hpp"'
marker = 'for (size_t b = 0; b < blocks; ++b)'
assert bench.count(marker) == 1
special = """if (streams == 1 && blocks >= 2 && blocks <= 5) {
          Delta d[5];
          vertical[blocks-1][3](text,end,profiles.data(),nullptr,d);
          for (size_t b=0; b<blocks; ++b) for (size_t k=0; k<4; ++k)
            score[0][k] += popcount(d[b].pos[k]&mask[b][k])-popcount(d[b].neg[k]&mask[b][k]);
        } else """
for name in ['control', 'bounded']:
    driver = bench[bench.index(include):bench.index('void by_length(')]
    # Avoid argument-dependent lookup of the global driver via Kernel.
    for call in ['hybrid(w,', 'drive<', 'cyclic(w,']:
        driver = driver.replace(call, name + '::' + call)
    if name == 'bounded':
        driver = driver.replace(marker, special + marker)
    Path(name + '.hpp').write_text('namespace ' + name + ' {\n' + driver + '}\n')

bench = bench.replace(marker, hook(False) + marker)
bench = bench.replace(include, '#include "vertical.hpp"\n#include "cyclic.hpp"')
Path('bench.cpp').write_text(bench)
cyclic = (root / 'symmetry/cyclic.hpp').read_text()
marker = 'for (size_t b=0; b<blocks; ++b)'
assert cyclic.count(marker) == 1
Path('cyclic.hpp').write_text(cyclic.replace(marker, hook(True) + marker))
