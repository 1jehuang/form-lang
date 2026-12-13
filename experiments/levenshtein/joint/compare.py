"""Compare exact joint schedules with the emitted AVX2 horizontal update."""
import re
import subprocess
import sys
from pathlib import Path
from statistics import median


def variants(p, m, width):
    old = f'''vpand ymm4, ymm2, {p}
vpadd{width} ymm4, ymm4, {p}
vpxor ymm4, ymm4, {p}
vpor ymm4, ymm4, ymm2
vpand ymm5, {p}, ymm4
vpxor ymm6, {p}, ymm15
vpandn ymm6, ymm4, ymm6
vpor ymm6, ymm6, {m}'''
    gates = f'''vpand ymm5, ymm2, {p}
vpor ymm6, {p}, ymm2
vpadd{width} ymm4, ymm5, {p}
vpxor ymm6, ymm6, ymm15
vpandn ymm6, ymm4, ymm6
vpandn ymm4, ymm4, {p}
vpor ymm6, ymm6, {m}
vpor ymm5, ymm5, ymm4'''.splitlines()
    yield old
    for order in ['01234567', '02134657', '10324576']:
        yield '\n'.join(gates[int(i)] for i in order)


def rewrite(text, variant):
    if 'vpandn ymm1, ymm6, ymm3' in text:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
        from joint.control import symmetric
        text = symmetric(text)
    count = 0
    for n in [0, 9, 11, 7]:
        for width in 'qdw':
            forms = list(variants(f'ymm{n}', f'ymm{n+1}', width))
            count += sum(text.count(form) for form in forms)
            for form in forms:
                text = text.replace(form, forms[variant])
    if count != 60:
        raise ValueError(f'Expected 60 recognized updates, found {count}')
    return text


def compare(d, inputs):
    scalar = Path(__file__).resolve().parents[1] / 'matrix/scalar.s'
    for i in range(4):
        source = d / f'v{i}.s'
        source.write_text(rewrite((d / 'native.s').read_text(), i))
        subprocess.run(['g++', '-Wl,-z,noexecstack', source, scalar, d / 'bench.o',
                        d / 'asm_row.o', d / 'sys_row.o', d / 'sys_simd.s', d / 'asm_simd.s',
                        '-o', d / f'v{i}'], check=True)
    for path in inputs:
        times = [[] for _ in range(4)]
        for i in [0, 1, 2, 3, 3, 2, 1, 0] * 3:
            out = subprocess.check_output(['taskset', '-c', '4', d / f'v{i}', path, '--native-only'], text=True)
            t = float(re.search(r'median ([\d.]+) ms', out)[1])
            print(path.name, i, t, flush=True)
            times[i].append(t)
        print(path.name, 'medians', [median(ts) for ts in times], flush=True)


if __name__ == '__main__':
    compare(Path(sys.argv[1]), list(map(Path, sys.argv[2:])))
