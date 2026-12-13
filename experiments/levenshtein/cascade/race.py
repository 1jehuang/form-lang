"""Race the cascade, parity shortcut and their combination in the same driver."""
import os
from subprocess import DEVNULL
from pathlib import Path
import re
from statistics import median
from subprocess import run, check_output
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]


def sub(body, old, new):
    if body.count(old) != 1:
        raise ValueError(f'expected one occurrence: {old}')
    return body.replace(old, new)


def rewrite(source, split, parity):
    chunks = source.split('.globl ')
    counts = [0, 0]
    for i, chunk in enumerate(chunks[1:], 1):
        name = chunk.splitlines()[0]
        if name.startswith(('fused','stagger_')):
            continue
        kind, suffix = name.split('_', 1)
        streams = dict(lev=1, pair=2, triple=3, quad=4, windows=3)[kind]
        lane = {'short16':'w', 'short32':'d'}.get(suffix, 'q')
        # The quad already uses all but one register. Keep its original state.
        defer = split and streams < 4
        restore = not parity and suffix not in ('first', 'next')
        if not (defer or restore):
            continue
        head, body = chunk.split(name+'_loop:\n')
        body, tail = body.split(name+'_done:\n')
        if defer:
            # Reuse the quad's scratch layout. Ymm7,8,15 hold persistent Q.
            body = body.replace('ymm7', 'ymm2').replace('ymm8', 'ymm4')
        for j in range(streams):
            p = 'ymm'+str([0,9,11,7][j])
            m = 'ymm'+str([1,10,12,8][j])
            if defer:
                q = 'ymm'+str([7,8,15][j])
                head = sub(head, 'cmp rdi, rsi', f'vpxor {q}, {q}, {q}\ncmp rdi, rsi')
                tail = f'vpandn {p}, {q}, {p}\n'+tail
                # Carry A in the P register. U and P now have independent ANDNOTs.
                op = f'vpand ymm5, ymm2, {p}'
                body = sub(body, op, op+f'\nvpandn {p}, {q}, {p}\nvpandn ymm5, {q}, ymm5')
                body = sub(body, f'vpandn {p}, ymm5, ymm3\nvpandn {p}, {p}, ymm6',
                           f'vpandn {q}, ymm5, ymm3\nvmovdqa {p}, ymm6')
                counts[0] += 1
            if restore:
                # Only on the final block: no outgoing high bit is needed.
                orig = f'''vpadd{lane} ymm4, ymm5, {p}
vpor ymm6, ymm6, ymm4
vpandn ymm4, ymm4, {p}
vpandn ymm6, {m}, ymm6
vpor ymm5, ymm5, ymm4
vpadd{lane} ymm6, ymm6, ymm6
vpadd{lane} ymm5, ymm5, ymm5'''
                alt = f'''vpadd{lane} ymm4, ymm5, {p}
vpandn ymm5, ymm2, {p}
vpor ymm6, ymm6, ymm4
vpxor ymm5, ymm5, ymm4
vpandn ymm6, {m}, ymm6
vpadd{lane} ymm6, ymm6, ymm6'''
                body = sub(body, alt, orig)
                counts[1] += 1
        chunks[i] = head+name+'_loop:\n'+body+name+'_done:\n'+tail
    assert counts == [48*split, 46*(1-parity)], counts
    return '.globl '.join(chunks)


def race(d, paths):
    run(['lake','build','FormLang.Experiments.MyersFused'], cwd=ROOT, check=True, stdout=DEVNULL)
    run(['lake','env','lean','--run',HERE/'Emit.lean',d], cwd=ROOT, check=True)
    source = (d/'native.s').read_text()
    driver = (HERE/'bench.cpp').read_text()
    kernel = driver.split('constexpr Kernel nativeCode',1)[1].split(';',1)[0]
    names = re.findall(r'^\.globl (\w+)',source,re.M)
    # Longest first so that lev_first does not prefix lev_first_last.
    pattern = r'\b('+'|'.join(sorted(names,key=len,reverse=True))+r')(?=\b|_)'
    declarations = driver.split('extern "C" {',1)[1].split('}',1)[0]
    modes = [(0,1),(0,0)] if '--retest' in sys.argv else [(0,0),(1,0),(0,1),(1,1)]
    with (d/'variants.hpp').open('w') as header, (d/'variants.s').open('w') as asm:
        tables = []
        for i,(s,p) in enumerate(modes):
            def rename(text): return re.sub(pattern,fr'v{i}_\1',text)
            print(rename(rewrite(source,s,p)),file=asm)
            print('extern "C" {', rename(declarations), '}',file=header)
            tables.append(rename(kernel))
        print('const Kernel variants[] = {'+','.join(tables)+'};',file=header)
    run([os.getenv('CXX','g++'),'-std=c++20','-O3','-mavx2','-mpopcnt','-DMASK_SEARCH','-DCOUNTER_SEARCH',
         '-I',d,'-Wl,-z,noexecstack',HERE/'bench.cpp',HERE/'matrix/scalar.s','sys_row.o','asm_row.o',
         'native.s','sys_simd.s','asm_simd.s','variants.s','-o','race'],cwd=d,check=True)
    order = (list(range(len(modes)))+list(reversed(range(len(modes)))))*4
    for path in paths:
        lines = check_output([d/'race',path],input=''.join(f'{i} {g}\n' for g in (99,0) for i in order),text=True).splitlines()
        print(lines[0])
        results = [[] for _ in modes]
        for index,line in zip(order,lines[1:1+len(order)],strict=True):
            results[index].append(float(line.split()[4]))
        for mode, times in zip(modes, results):
            cycles = [float(line.split()[0].split('=')[1]) for i,line in
                      zip(order,lines[1+len(order):],strict=True) if modes[i]==mode]
            print(mode,median(times),median(cycles),times,flush=True)


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin')+':'+os.environ['PATH']
    with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        race(Path(tmp),[x for x in sys.argv[1:] if x!='--retest'])
