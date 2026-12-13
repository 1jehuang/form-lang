"""Enumerate minimal accumulator chains for both Myers positive masks."""
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pyopencl"]
# ///
from itertools import product
import numpy as np
import pyopencl as cl
from pathlib import Path
from subprocess import run, check_output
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
    for pos, neg in [('ymm0', 'ymm1'), ('ymm9', 'ymm10')]:
        for path, dst, a, b, c in [(first, 'ymm6', pos, 'ymm4', neg),
                                    (second, pos, 'ymm3', 'ymm6', 'ymm5')]:
            regs = dict(a=a, b=b, c=c, ones='ymm15', t=dst)
            def emit(seq):
                return '\n'.join(f'{OPS[op]} {dst}, {regs[x]}, {regs[y]}' for op, x, y in seq)
            original = emit(CURRENT)
            if text.count(original) != (8 if pos == 'ymm0' else 4):
                raise ValueError('unexpected Myers loop shape')
            text = text.replace(original, emit(path))
    return text


def search(words, d):
    history = History('mask-search', words)
    cxx = os.environ.get('CXX', 'g++')
    run(['lake', 'build', 'FormLang.Experiments.MyersSimd'], cwd=ROOT, check=True)
    run(['lake', 'env', 'lean', '--run', HERE/'Emit.lean', d], cwd=ROOT, check=True)
    run([cxx, '-std=c++20', '-O3', '-mavx2', '-mpopcnt', '-c', HERE/'bench.cpp',
         '-o', d/'bench.o'], check=True)
    text = (d/'native.s').read_text()
    paths = chains(history)
    if len(paths) != 8 or BASE not in paths or CURRENT not in paths:
        raise RuntimeError(f"unexpected GPU search result: {paths}")
    for i, path in enumerate(paths):
        print(i, path, flush=True)
    base = (paths.index(BASE),)*2
    order = list(product(range(len(paths)), repeat=2))
    random.Random(123).shuffle(order)

    def measure(pair, phase='sweep'):
        exe = d / ('bench%d_%d' % pair)
        if not exe.exists():
            src = rewrite(text, *(paths[i] for i in pair))
            (d/'variant.s').write_text(src)
            run([cxx, '-Wl,-z,noexecstack', 'bench.o', 'sys_row.o', 'asm_row.o',
                 HERE/'matrix/scalar.s', 'sys_simd.s', 'asm_simd.s', 'variant.s', '-o', exe], cwd=d, check=True)
        result = check_output([exe, words, '--native-only'], text=True)
        if not history.native(result.splitlines()[-1], variant=str(pair), phase=phase):
            raise ValueError('missing candidate timing')
        ms = float(re.search(r'median (\S+) ms', result)[1])
        print(pair, ms, 'ms', flush=True)
        return ms

    best = min(order, key=measure)
    current = (paths.index(CURRENT),)*2
    print('Retest: baseline', base, 'current', current, 'selected', best, flush=True)
    for pair in [base, current, best, best, current, base] * 3:
        measure(pair, 'retest')


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + os.pathsep + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        search(Path(sys.argv[1]).resolve(), Path(tmp))
