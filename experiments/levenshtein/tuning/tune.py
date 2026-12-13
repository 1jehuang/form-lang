# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""GPU validity filter + counter-directed paired AVX2 search on Panther Lake."""
import argparse
import itertools
import os
from pathlib import Path
import random
import re
from statistics import median
from subprocess import run, Popen, PIPE
import sys
import tempfile

import numpy as np
import pyopencl as cl

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from search import build_variants, ROOT, History

OPS = ('vpand','vpor','vpxor','vpandn')
ORIGINAL = ((3,0,2),(3,1,2),(3,5,0))


def screen(history):
    gpu = next(d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU))
    ctx = cl.Context([gpu])
    q = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
    code = cl.Program(ctx,(HERE/'screen.cl').read_text()).build()
    hits = np.zeros(1025,np.uint32)
    buf = cl.Buffer(ctx,cl.mem_flags.READ_WRITE|cl.mem_flags.COPY_HOST_PTR,hostbuf=hits)
    event = code.valid(q,(144**3,),None,buf,np.uint32(len(hits)-1))
    cl.enqueue_copy(q,hits,buf).wait()
    if hits[0] >= len(hits):
        raise RuntimeError('GPU hit overflow')
    solutions = set()
    for raw in hits[1:1+int(hits[0])]:
        seq = []
        values = [60,48,42,63]
        for i in range(3):
            digit = int(raw)//144**i % 144
            op, a, b = digit%4, digit//4%6, digit//24
            if op != 3 and a>b:
                a,b = b,a
            x,y = values[a],values[b]
            values.append((x&y,x|y,x^y,~x&y)[op])
            seq.append((op,a,b))
        if (values[4],values[6]) != (2,52):
            raise ValueError('GPU mismatch')
        solutions.add(tuple(seq))
    if ORIGINAL not in solutions:
        raise ValueError('control missing')
    history.record('transfer search',gpu=gpu.name,candidates=144**3,survivors=int(hits[0]),
                   unique=len(solutions),kernel_ms=(event.profile.end-event.profile.start)/1e6)
    return [ORIGINAL]+sorted(solutions-{ORIGINAL})


def lower(seq,p,m):
    r = ['ymm6','ymm5','ymm3','ymm15',m,p]
    return [f'{OPS[op]} {dst}, {r[a]}, {r[b]}' for (op,a,b),dst in zip(seq,[m,p,p],strict=True)]


def generate(text, seq, order, fold, align):
    for n in (0,9,11,7):
        p,m = f'ymm{n}',f'ymm{n+1}'
        before = '\n'.join(lower(ORIGINAL,p,m))
        if text.count(before) != {0:24,9:18,11:12,7:6}[n]:
            raise ValueError('unrecognized emitter')
        text = text.replace(before,'\n'.join(lower(seq,p,m)))
        for width in 'qdw':
            body = [f'vpand ymm5, ymm2, {p}', f'vpor ymm6, {p}, ymm2',
                    f'vpadd{width} ymm4, ymm5, {p}', 'vpor ymm6, ymm6, ymm4',
                    f'vpandn ymm4, ymm4, {p}', f'vpandn ymm6, {m}, ymm6',
                    'vpor ymm5, ymm5, ymm4']
            text = text.replace('\n'.join(body),'\n'.join(body[int(i)] for i in order))
    if align:
        text = re.sub(r'^(\w+_loop:)$',r'.p2align 5\n\1',text,flags=re.M)
    if fold:
        result = []
        offset = 0
        for line in text.splitlines():
            if line=='lea rcx, [rcx+64]':
                offset += 64
                continue
            if offset and line=='cmp rdi, rsi':
                result.append(f'add rcx, {offset}')
                offset = 0
            if offset:
                line = line.replace('[rcx]',f'[rcx+{offset}]').replace('[rcx+32]',f'[rcx+{offset+32}]')
            result.append(line)
        text = '\n'.join(result)+'\n'
    return text


def unroll(text):
    def expand(match):
        name,body = match.groups()
        # rax is overwritten with a byte at every step. XOR is sufficient
        # for the low bit of (end - start) and avoids clobbering the pointers.
        return (f'mov rax, rsi\nxor rax, rdi\ntest al, 1\njnz {name}_odd\n'
                f'{name}_loop:\n{body}{name}_odd:\n{body}cmp rdi, rsi\njne {name}_loop')
    result, count = re.subn(r'^(\w+)_loop:\n(.*?)cmp rdi, rsi\njne \1_loop',
                            expand,text,flags=re.M|re.S)
    if count != 24:
        raise ValueError('unexpected loop count')
    return result


def trial(d, files, sources, phase, history, order, detailed=False):
    names = list(sources)
    control = [i for i,name in enumerate(names) if name == 'unfused']
    build_variants(d,sources.values(),counters=True,unfused=control)
    rows = []
    for file,h in zip(files,history,strict=True):
        with Popen([d/'sweep',file],stdin=PIPE,stdout=PIPE,text=True) as worker:
            if 'pairs, sum' not in worker.stdout.readline():
                raise RuntimeError('failed reference validation')
            def ask(i, group):
                print(i,group,file=worker.stdin,flush=True)
                line = worker.stdout.readline().strip()
                if not line:
                    raise RuntimeError('counter worker stopped')
                return line
            for name in order:
                i = names.index(name)
                counters = {}
                for group in range(6 if detailed else 1):
                    for s in ask(i,group).split():
                        k,v = s.split('=')
                        counters[k] = float(v)
                line = ask(i,6)
                if not h.native(line,variant=name,phase=phase,counters=counters):
                    raise RuntimeError(line)
                ms = float(line.split()[4])
                rows.append((file,name,ms,counters))
                print(file.name,phase,name,ms,int(counters['cycles']),flush=True)
            worker.stdin.close()
            if worker.wait():
                raise RuntimeError('worker failed')
    return rows


def main(d, files):
    if len(os.sched_getaffinity(0))!=1:
        sys.exit('Pin to one Panther Lake P-core with taskset -c 1')
    run(['lake','build','FormLang.Experiments.MyersFused'],cwd=ROOT,check=True)
    run(['lake','env','lean','--run',HERE.parent/'Emit.lean',d],cwd=ROOT,check=True)
    text = (d/'native.s').read_text().split('# fused kernels',1)[0]
    histories = [History('counter-search',f) for f in files]
    control = trial(d,files,{'unfused':text,'g0':text},'fusion',histories,
                    ['unfused','g0','g0','unfused']*3, True)
    for file in files:
        for key in ('unfused','g0'):
            sample = [r for r in control if r[:2]==(file,key)]
            print('fusion summary',file.name,key,median(r[2] for r in sample),
                  median(r[3]['cycles'] for r in sample),flush=True)
    solutions = screen(histories[0])
    print('GPU verified',len(solutions),'unique sequences',flush=True)
    seed = {f'g{i}':generate(text,s,'0123456',False,False) for i,s in enumerate(solutions)}
    assert seed['g0']==text
    rows = trial(d,files,seed,'transfer',histories,list(seed),True)
    # Choose a parent by geometric-mean relative cycles, not absolute times
    # across workloads. Require a raw counter pass for feedback.
    def rank(rows):
        def cycles(f,key):
            return median(r[3]['cycles'] for r in rows if r[:2]==(f,key))
        return sorted(dict.fromkeys(r[1] for r in rows),key=lambda key:
            np.mean([np.log(cycles(f,key)/cycles(f,'g0')) for f in files]))
    parent = rank(rows)[0]
    baseline = [r[3] for r in rows if r[1]=='g0']
    pressure = {k:median(c[k]/c['slots'] for c in baseline) for k in ('memory','backend','frontend')}
    print('baseline',baseline,'pressure',pressure,'parent',parent,flush=True)
    # Dispatch stalls favor dependency scheduling. Memory or fetch pressure
    # widens the space for address folding or instruction alignment.
    schedules = [''.join(p) for p in itertools.permutations('0123456')
                 if all(p.index(a)<p.index(b) for a,b in ('02','13','23','34','35','46'))]
    rng = random.Random(1729)
    rng.shuffle(schedules)
    n = 10 if pressure['backend']-pressure['memory'] > pressure['frontend'] else 4
    candidates = {'g0':text,parent:seed[parent]}
    for order in schedules[:n]:
        for fold,align in [(False,False),(True,False),(False,True)]:
            if not fold and align and pressure['frontend']<0.05 and order!=schedules[0]:
                continue
            if fold and pressure['memory']<0.05 and order!=schedules[0]:
                continue
            key = f'{parent}-{order}-{int(fold)}{int(align)}'
            code = generate(text,solutions[int(parent[1:])],order,fold,align)
            if code not in candidates.values():
                candidates[key] = code
    # Also test pairs of transitions per branch. Use the length parity to
    # peel exactly one byte when necessary, with no read past the end.
    for name in {'g0':None, parent:None}:
        candidates[name+'-two'] = unroll(candidates[name])
    order = list(candidates)
    rng.shuffle(order)
    second = trial(d,files,candidates,'schedule',histories,order+order[::-1])
    winner = next(k for k in rank(second) if k!='g0')
    print('challenger',winner,'formula',solutions[int(parent[1:])],flush=True)
    final = trial(d,files,{'g0':text,winner:candidates[winner]},'holdout',histories,
                  ['g0',winner,winner,'g0']*4)
    for f in files:
        for name in ('g0',winner):
            group = [r for r in final if r[:2]==(f,name)]
            print(f.name,name,'ms',median(r[2] for r in group),'cycles',median(r[3]['cycles'] for r in group))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',type=Path,nargs='+')
    args = parser.parse_args()
    os.environ['PATH'] = str(Path.home()/'.elan/bin')+':'+os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        main(Path(tmp),[f.resolve() for f in args.inputs])
