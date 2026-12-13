"""Enumerate minimal accumulator chains for both Myers positive masks."""
from itertools import product
from pathlib import Path
from subprocess import run, check_output
import os, random, re, sys, tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OPS = ('vpand', 'vpor', 'vpxor', 'vpandn')
BASE = ((1, 'a', 'b'), (2, 't', 'ones'), (1, 't', 'c'))
CURRENT = ((2, 'a', 'ones'), (3, 'b', 't'), (1, 't', 'c'))


def chains():
    # Each byte encodes the eight inputs in MyersOpt.lean row order.
    inputs = dict(t=None, a=0xaa, b=0xcc, c=0xf0, ones=255, zero=0)
    target = inputs['c'] | (~(inputs['a'] | inputs['b']) & 255)
    def visit(path, values):
        for x, y in product(values, repeat=2):
            if bool(path) != ('t' in (x, y)):
                continue
            a, b = values[x], values[y]
            for op, z in enumerate((a & b, a | b, a ^ b, ~a & b)):
                if op != 3 and list(values).index(x) > list(values).index(y):
                    continue
                candidate = path + ((op, x, y),)
                if z == target:
                    assert len(candidate) == 3
                    yield candidate
                elif len(candidate) < 3 and z not in values.values():
                    yield from visit(candidate, dict(values, t=z))
    return list(visit((), inputs))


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
    cxx = os.environ.get('CXX', 'g++')
    run(['lake', 'build', 'FormLang.Experiments.Levenshtein'], cwd=ROOT, check=True)
    run(['lake', 'env', 'lean', '--run', HERE/'Emit.lean', d], cwd=ROOT, check=True)
    run([cxx, '-std=c++20', '-O3', '-mavx2', '-mpopcnt', '-c', HERE/'bench.cpp',
         '-o', d/'bench.o'], check=True)
    text = (d/'native.s').read_text()
    paths = chains()
    assert BASE in paths and len(paths) == 8
    for i, path in enumerate(paths):
        print(i, path, flush=True)
    base = (paths.index(BASE),)*2
    order = list(product(range(len(paths)), repeat=2))
    random.Random(123).shuffle(order)

    def measure(pair):
        exe = d / ('bench%d_%d' % pair)
        if not exe.exists():
            src = rewrite(text, *(paths[i] for i in pair))
            (d/'variant.s').write_text(src)
            run([cxx, '-Wl,-z,noexecstack', 'bench.o', 'sys_row.o', 'asm_row.o',
                 HERE/'matrix/scalar.s', 'variant.s', '-o', exe], cwd=d, check=True)
        result = check_output([exe, words, '--native-only'], text=True)
        ms = float(re.search(r'median (\S+) ms', result)[1])
        print(pair, ms, 'ms', flush=True)
        return ms

    best = min(order, key=measure)
    current = (paths.index(CURRENT),)*2
    print('Retest: baseline', base, 'current', current, 'selected', best, flush=True)
    for pair in [base, current, best, best, current, base] * 3:
        measure(pair)


if __name__ == '__main__':
    os.environ['PATH'] = str(Path.home()/'.elan/bin') + os.pathsep + os.environ['PATH']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        search(Path(sys.argv[1]).resolve(), Path(tmp))
