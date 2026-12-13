# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
"""Synthesize one side of the unit edit-distance cell from its definition."""
from itertools import permutations, product, combinations
from pathlib import Path
from statistics import median
from time import perf_counter
import argparse
import sys
import numpy as np
import pyopencl as cl

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from lev_history import History
CODES = list(permutations(range(4), 3))  # images of -1, 0, +1
OPS = ('&','|','^','~&','&~')


def specification():
    # NW corner = 0, adjacent corners = v,h. Derive equivalence classes
    # of (h,match) by identical action on all possible v, not by guessing.
    delta = (-1,0,1)
    classes = {}
    for h, match in product(delta, (False,True)):
        action = tuple(min(v+1,h+1,int(not match))-v for v in delta)
        classes.setdefault(action,[]).append((h,match))
    if len(classes) != 2:
        raise ValueError(classes)
    actions = sorted(classes,reverse=True)
    print('Transfer classes:', [(a, classes[a]) for a in actions])
    return [actions[x][v]+1 for v,x in product(range(3),range(2))]


def encode(code, states):
    return tuple(sum(((code[s]>>b)&1)<<i for i,s in enumerate(states)) for b in (0,1))


def decode(key, compact, tab):
    if key == 0xffffffff:
        return None
    r = [*tab[:2],42,63]
    ops = []
    id = key & ((1<<20)-1)
    for n in range(4,4+(key>>29)):
        if n == 7:
            pair,op = divmod((key>>20)&511,5)
            j,i = divmod(pair,7)
        elif compact:
            id,d = divmod(id,5*n*(n-1)//2)
            pair,op = divmod(d,5)
            i,j = [(i,j) for j in range(n) for i in range(j)][pair]
        else:
            id,d = divmod(id,4*n*n)
            pair,op = divmod(d,4)
            j,i = divmod(pair,n)
        a,b = r[i],r[j]
        r.append((a&b,a|b,a^b,~a&b,~b&a)[op])
        ops.append((op,i,j))
    if not all(t in r for t in tab[2:]):
        raise ValueError((tab,ops,r))
    return ops,tuple(r.index(t) for t in tab[2:])


def verify_costs(tables):
    """Independent exact BFS of reachable sets, not GPU instruction tuples."""
    targets = {tuple(sorted(t[2:])) for t in tables}
    costs = {}
    for inputs in {tuple(sorted(t[:2])) for t in tables}:
        frontier = {frozenset((*inputs,0,42,63))}
        for depth in range(1,5):
            new = set()
            for values in frontier:
                for x,y in combinations(values,2):
                    for z in (x&y,x|y,x^y,~x&y,~y&x):
                        if z in values:
                            continue
                        for pair in targets:
                            if z in pair and sum(pair)-z in values:
                                costs.setdefault((inputs,pair),depth)
                        if depth < 4:
                            new.add(values | {z})
            frontier = new
    return [costs.get((tuple(sorted(t[:2])),tuple(sorted(t[2:]))),7) for t in tables]


def formula(solution):
    ops,outputs = solution
    r = ['a','b','x','1']
    for op,i,j in ops:
        u,v = r[i],r[j]
        r.append(f'({u}{OPS[op]}{v})' if op < 3 else
                 f'(~{u}&{v})' if op == 3 else f'({u}&~{v})')
    return tuple(r[i] for i in outputs)


def main(benchmark):
    states = specification()
    tables = [encode(a,[0,0,1,1,2,2])+encode(b,states) for a,b in product(CODES,repeat=2)]
    # Wire renaming preserves cost. Search one representative per unordered
    # pair of source columns and unordered pair of requested output columns.
    canonical = [tuple(sorted(t[:2])+sorted(t[2:])) for t in tables]
    unique, inverse = np.unique(np.array(canonical,np.uint8),axis=0,return_inverse=True)
    inverse = inverse.ravel()
    gpu = next((d for p in cl.get_platforms() for d in p.get_devices(cl.device_type.GPU)),None)
    if gpu is None:
        raise RuntimeError('requires an OpenCL GPU')
    ctx = cl.Context([gpu])
    q = cl.CommandQueue(ctx,properties=cl.command_queue_properties.PROFILING_ENABLE)
    source = (HERE/'transfer.cl').read_text()
    modes = [0,1,2] if benchmark else [2]
    kernels = {i:cl.Program(ctx,source).build(options=f'-DCOMPACT={i}').synth for i in ({0,1} if benchmark else {1})}
    print(gpu.name,flush=True)
    full = np.array(tables,np.uint8)
    tasks = [full,full,unique]
    inputs = {i:cl.Buffer(ctx,cl.mem_flags.READ_ONLY|cl.mem_flags.COPY_HOST_PTR,hostbuf=tasks[i]) for i in modes}
    keys = np.empty(len(full),np.uint32)
    out = cl.Buffer(ctx,cl.mem_flags.READ_WRITE,keys.nbytes)
    results = [None]*3
    times = [[],[],[]]
    sizes = [64*100*144,30*50*75,30*50*75]
    for trial in range(8 if benchmark else 1):
        for i in (modes if trial%2==0 else reversed(modes)):
            start = perf_counter()
            ids = keys[:len(tasks[i])]
            cl.enqueue_fill_buffer(q,out,np.uint32(0xffffffff),0,ids.nbytes)
            ev = kernels[int(i>0)](q,(sizes[i],len(ids)),None,inputs[i],out)
            cl.enqueue_copy(q,ids,out).wait()
            elapsed = (perf_counter()-start)*1000
            if results[i] is not None and not np.array_equal(results[i],ids):
                raise ValueError('nondeterministic witness')
            results[i] = ids.copy()
            if not benchmark or trial>=2:
                times[i].append(((ev.profile.end-ev.profile.start)/1e6,elapsed))
    expected = verify_costs(tables) if benchmark else (results[2]>>29)[inverse]
    h = History('encoding-search')
    for i in modes:
        name = ['dense','compact','compact-symmetry'][i]
        costs = results[i]>>29
        if not np.array_equal(costs[inverse] if i==2 else costs,expected):
            raise ValueError('GPU and independent BFS costs disagree')
        for k,t in zip(results[i],tasks[i]):
            decode(int(k),i!=0,t.tolist())
        ms,host = map(median,zip(*times[i]))
        print(name,ms,'ms kernel',host,'ms dispatch')
        h.record(name,gpu=gpu.name,kernel_ms=ms,dispatch_ms=host,candidates=sizes[i]*len(tasks[i]),
                 n=len(times[i]),samples_ms=[k for k,_ in times[i]],validation='truth tables + independent BFS' if benchmark else 'truth tables')
    # Undo source/output column permutations before printing each formula.
    def solution(index):
        t = tables[index]
        ops,outputs = decode(int(results[2][inverse[index]]),True,canonical[index])
        def wire(x):
            return 1-x if x<2 and t[0]>t[1] else x
        ops = [(op,wire(i),wire(j)) for op,i,j in ops]
        if t[2]>t[3]:
            outputs = outputs[::-1]
        return formula((ops,outputs))
    costs = np.array(expected).reshape(24,24)
    print('cost counts (7 means >4)',np.unique(costs,return_counts=True))
    print('minimum same encoding',2*min(costs.diagonal()))
    best = min((costs[i,j]+costs[j,i]) for i,j in product(range(24),repeat=2))
    for i,a in enumerate(CODES):
        for j,b in enumerate(CODES):
            if costs[i,j]+costs[j,i] == best and i<j:
                print(a,b,solution(24*i+j),solution(24*j+i))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--benchmark',action='store_true',help='time all modes and independently verify costs')
    main(parser.parse_args().benchmark)
