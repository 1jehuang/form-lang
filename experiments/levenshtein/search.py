"""Enumerate minimal accumulator chains for both Myers positive masks."""
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
from itertools import product
import numpy as np
import pyopencl as cl
from pathlib import Path
from subprocess import run, Popen, PIPE
from time import perf_counter
import os, random, re, sys, tempfile
from lev_history import History

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OPS = ('vpand', 'vpor', 'vpxor', 'vpandn')
BASE = ((1, 'a', 'b'), (2, 't', 'ones'), (1, 't', 'c'))
CURRENT = ((2, 'a', 'ones'), (3, 'b', 't'), (1, 't', 'c'))


def chains(history=None):
    devices = [dev for p in cl.get_platforms()
               for dev in p.get_devices(device_type=cl.device_type.GPU)]
    if not devices:
        raise RuntimeError('GPU search requires an OpenCL GPU device')
    ctx = cl.Context([devices[0]])
    queue = cl.CommandQueue(ctx, properties=cl.command_queue_properties.PROFILING_ENABLE)
    program = cl.Program(ctx, (HERE/'masks.cl').read_text()).build()
    # First gate has two inputs and four opcodes. Remaining gates take the
    # accumulator and one input, with both orders for asymmetric ANDNOT.
    hits = np.empty(5*5*4 * 25 * 25, dtype=np.uint8)
    flags = cl.Buffer(ctx, cl.mem_flags.WRITE_ONLY, hits.nbytes)
    event = program.screen(queue, hits.shape, None, flags)
    cl.enqueue_copy(queue, hits, flags).wait()
    elapsed = (event.profile.end - event.profile.start) / 1000
    if history is not None:
        history.record('Mask screening', gpu=devices[0].name, candidates=len(hits),
                       survivors=int(np.count_nonzero(hits)), kernel_ms=elapsed/1000,
                       proof='MyersOpt: isolated three-gate minimum, not GPU code')
    print(f'{devices[0].name}: {len(hits)} chains, {elapsed:.1f} us kernel only', flush=True)
    inputs = ('a', 'b', 'c', 'ones', 'zero')
    paths = []
    for index in np.flatnonzero(hits).tolist():
        first, rest = divmod(index, 625)
        xy, op = divmod(first, 4)
        x, y = divmod(xy, 5)
        path = [(op, inputs[x], inputs[y])]
        for code in divmod(rest, 25):
            arg, op = divmod(code, 5)
            path.append((3, inputs[arg], 't') if op == 4 else (op, 't', inputs[arg]))
        paths.append(tuple(path))
    # Preserve the published DFS numbering (t precedes other inputs).
    order = ('t',) + inputs
    return sorted(paths, key=lambda seq: [(order.index(x), order.index(y), op)
                                          for op, x, y in seq])


def rewrite(text, first, second):
    for pos, neg in [('ymm0', 'ymm1'), ('ymm9', 'ymm10'), ('ymm11', 'ymm12'), ('ymm7', 'ymm8')]:
        for path, dst, a, b, c in [(first, 'ymm6', 'ymm2', 'ymm4', neg),
                                    (second, pos, 'ymm3', 'ymm6', 'ymm5')]:
            regs = dict(a=a, b=b, c=c, ones='ymm15', t=dst)
            def emit(seq):
                return '\n'.join(f'{OPS[op]} {dst}, {regs[x]}, {regs[y]}' for op, x, y in seq)
            if dst == 'ymm6':
                # PH uses a = Pv | Eq, b = sum. Keep a in the now-dead
                # Eq register so paths starting with b cannot clobber a.
                # Preserve the exact joint schedule for the control.
                if path == CURRENT:
                    continue
                from joint.compare import variants
                for width in 'qdw':
                    original = list(variants(pos, neg, width))[1]
                    if text.count(original) != {'q':4, 'd':1, 'w':1}[width] * {'ymm0':4, 'ymm9':3, 'ymm11':2, 'ymm7':1}[pos]:
                        raise ValueError('unexpected joint horizontal update')
                    ops = original.splitlines()
                    ops[1] = f'vpor ymm2, {pos}, ymm2'
                    ops[3:7] = [emit(path), ops[5]]
                    text = text.replace(original, '\n'.join(ops))
            else:
                original = emit(CURRENT)
                if text.count(original) != {'ymm0': 24, 'ymm9': 18, 'ymm11': 12, 'ymm7': 6}[pos]:
                    raise ValueError('unexpected Myers loop shape')
                text = text.replace(original, emit(path))
    return text


def build_variants(d, sources, *, counters=False, unfused=()):
    # Rename both public and private loop symbols. Generate typed C++ tables
    # so the timed loop uses the same dispatch as the normal benchmark.
    tables = []
    with (d/'variants.s').open('w') as asm, (d/'variants.hpp').open('w') as header:
        for index, source in enumerate(sources):
            source = source.split('# fused kernels',1)[0]
            prefix = f'mask{index}_'
            body = re.sub(r'\b(lev_|pair_|triple_|quad_)', prefix + r'\1', source)
            print(body, file=asm)
            names = [prefix + kind + suffix for kind in ('lev_', 'pair_', 'triple_', 'quad_')
                     for suffix in ('first_last', 'first', 'next', 'next_last', 'short32', 'short16')]
            single, paired, triple, quad = [','.join(names[i:i+6]) for i in (0, 6, 12, 18)]
            print('extern "C" { Sweep ' + single + '; Pair ' + paired + '; Triple ' + triple + '; Quad ' + quad + '; }', file=header)
            fused = ',{},{fused2,fused3,fused4,fused5}' if counters and index not in unfused else ''
            tables.append('{{' + single + '},{' + paired + '},{' + triple + '},{' + quad + '}' + fused + '}')
        print('const Kernel variants[] = {' + ',\n'.join(tables) + '};', file=header)
    run([os.environ.get('CXX', 'g++'), '-std=c++20', '-O3', '-mavx2', '-mpopcnt',
         *(['-DCOUNTER_SEARCH'] if counters else []), '-DMASK_SEARCH', '-I', d, '-Wl,-z,noexecstack', HERE/'bench.cpp',
         'sys_row.o', 'asm_row.o', HERE/'matrix/scalar.s', 'sys_simd.s', 'asm_simd.s',
         'native.s', 'variants.s', '-o', 'sweep'], cwd=d, check=True)


def search(words, d):
    start = perf_counter()
    history = History('mask-search', words)
    run(['lake', 'build', 'FormLang.Experiments.MyersFused'], cwd=ROOT, check=True)
    run(['lake', 'env', 'lean', '--run', HERE/'Emit.lean', d], cwd=ROOT, check=True)
    from joint.control import symmetric
    text = symmetric((d/'native.s').read_text())
    paths = chains(history)
    if len(paths) != 8 or BASE not in paths or CURRENT not in paths:
        raise RuntimeError(f"unexpected GPU search result: {paths}")
    for i, path in enumerate(paths):
        print(i, path, flush=True)
    base = (paths.index(BASE),)*2
    order = list(product(range(len(paths)), repeat=2))
    random.Random(123).shuffle(order)

    build_variants(d, (rewrite(text, a, b) for a,b in product(paths, repeat=2)))
    with Popen([d/'sweep', words], stdin=PIPE, stdout=PIPE, text=True) as worker:
        header = worker.stdout.readline().strip()
        if not re.fullmatch(r'\d+ words, \d+ pairs, sum \d+', header):
            raise RuntimeError('missing reference result')
        print(header)
        ready = perf_counter()

        def measure(pair, phase='sweep'):
            print(pair[0]*len(paths)+pair[1], file=worker.stdin, flush=True)
            result = worker.stdout.readline()
            if not history.native(result, variant=str(pair), phase=phase, recurrence="joint-control"):
                raise ValueError(f'missing timing for {pair}')
            ms = float(re.search(r'median (\S+) ms', result)[1])
            print(pair, ms, 'ms', flush=True)
            return ms

        best = min(order, key=measure)
        current = (paths.index(CURRENT),)*2
        print('Retest: baseline', base, 'symmetric control', current, 'selected', best, flush=True)
        for pair in [base, current, best, best, current, base] * 3:
            measure(pair, 'retest')
        worker.stdin.close()
        if worker.wait() != 0:
            raise RuntimeError('mask search worker failed')
    print(f'Setup {ready-start:.3f}s, trials {perf_counter()-ready:.3f}s')


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + os.pathsep + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        search(Path(sys.argv[1]).resolve(), Path(tmp))
