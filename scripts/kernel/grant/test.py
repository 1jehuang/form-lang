"""Run the production build, boundary oracle and re-stamped flow mutants."""
from hashlib import sha256
from pathlib import Path
from struct import pack
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter
import os
import re
import shutil

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[2] / 'form'
MAX = 2**64 - 1


def boundaries(binary):
    count = 0

    def check(data, expected=None):
        nonlocal count
        p = run([binary], input=data, capture_output=True, timeout=3)
        want = (1, b'') if expected is None else (0, pack('<2Q', *expected))
        if (p.returncode, p.stdout) != want:
            raise AssertionError((data.hex(), want, p))
        count += 1

    baseline = (1, 129, 1, 1, 2, 128, 3072, 1, 1)
    frame = pack('<9Q', *baseline)
    check(frame, (1, 128))
    check(pack('<9Q', 2, 3073, 1, 2, 2, 3072, 3072, 1, 1), (2, 3072))
    check(pack('<9Q', 2, 999, 8, 1, 1, 128, 1024, 7, 100), (1, 899))
    check(pack('<9Q', MAX, MAX, MAX, 1, 2, 128, 3072, MAX, 1), (2, 3072))
    check(pack('<9Q', 1, MAX, 1, 1, 1, 128, 128, 1, MAX - 128), (1, 128))
    check(pack('<9Q', 1, MAX, 1, 1, 1, 128, 128, 1, MAX - 127))
    # Paid shares are indivisible. Exercise every admitted ceiling,
    # including partial headroom, plus the former 2-CPU boundary.
    for cores in range(1, 17):
        for free in (cores - 1, cores, cores + 1, MAX):
            exact = pack('<9Q', free, 129, 1, cores, cores, 128, 3072, 1, 1)
            check(exact, (cores, 128) if free >= cores else None)
            elastic = pack('<9Q', free, 129, 1, 1, cores, 128, 3072, 1, 1)
            check(elastic, (min(free, cores), 128) if free else None)
    check(pack('<9Q', MAX, MAX, 1, 17, 17, 128, 3072, 1, 1))
    # Explicit paid memory requests are indivisible too. Vary only memory
    # headroom and compare against elastic requests with the same ceiling.
    for mib in (3072, 3073, 4097, 29696, 49152):
        for delta in (-1, 0, 1):
            free = mib + 64 + delta
            check(pack('<9Q', 16, free, 1, 16, 16, mib, mib, 1, 64),
                  (16, mib) if delta >= 0 else None)
            check(pack('<9Q', 16, free, 1, 16, 16, 128, mib, 1, 64),
                  (16, min(mib, free - 64)))
        # A wrapping minimum + overhead must never turn denial into success.
        check(pack('<9Q', 16, MAX, 1, 16, 16, mib, mib, 1, MAX - mib), (16, mib))
        check(pack('<9Q', 16, MAX, 1, 16, 16, mib, mib, 1, MAX - mib + 1))
        check(pack('<9Q', 16, mib, 1, 16, 16, mib, mib, 1, MAX))
    check(pack('<9Q', 16, MAX, 1, 16, 16, 49153, 49153, 1, 1))
    check(pack('<9Q', 16, MAX, 1, 16, 16, 128, 49153, 1, 1))
    for i in range(len(frame)):
        check(frame[:i])
    check(frame + b'\0')
    check(frame * 2)
    check(b'\xff' * 72)
    for i, invalid in enumerate(((0,), (0, 1, 128), (0,), (0, 2, 3), (0, 17, MAX),
                                 (0, 127, 129, 3073), (127, 49153, MAX), (0, 2), (0, 2, MAX))):
        for value in invalid:
            words = list(baseline)
            words[i] = value
            check(pack('<9Q', *words))
    return count


def mutations(work):
    for src in HERE.glob('Grant*.form'):
        shutil.copy(src, work)
    for before, after, obligation in (
        ('low high 1 16', 'low high 1 17', 'tenantMain'),
        ('low high 1 16', 'low high 1 2', 'tenantMain'),
        ('low high 128 49152', 'low high 128 3072', 'tenantMain'),
        ('low high 128 49152', 'low high 128 49153', 'tenantMain'),
        ('free - reserve', 'free + reserve', 'grantRange'),
        ('disk < request', 'disk > request', 'tenantMain'),
        ('tenantRead 0 p 1', 'tenantRead 0 p 0', 'grantFrame_again'),
    ):
        original = (HERE / 'Grant.form').read_text()
        if original.count(before) != 1:
            raise AssertionError(before)
        source = original.replace(before, after)
        (work / 'Grant.form').write_text(source)
        # Refresh the source stamp, leaving the original contract intact.
        stamp = sha256(b'Grant\0' + source.encode() + b'\0GrantLaw\0' +
                       (work / 'GrantLaw.form').read_bytes() + b'\0').hexdigest()
        profile = (HERE / 'GrantProfile.form').read_text()
        model = work / 'GrantProfile.form'
        model.write_text(re.sub(r'module Grant \w+', 'module Grant ' + stamp, profile))
        key = profile.split()[-1]
        pin = f'2:{sha256(model.read_bytes()).hexdigest()}:{key} GrantEntry Grant'
        p = run([FORM, '--assembly-set', '--architecture', pin, 'GrantEntry.form', 'asm'], cwd=work,
                capture_output=True, text=True, timeout=15)
        if (p.returncode != 1 or f'ArchFlow_{obligation} failed type checking' not in p.stderr
                or any((work / 'asm').iterdir())):
            raise AssertionError(p)


if __name__ == '__main__':
    with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        binary = work / 'form-grant'
        start = perf_counter()
        build = run([HERE / 'build.sh', binary], capture_output=True, timeout=30)
        if build.returncode:
            raise AssertionError(build)
        built = perf_counter()
        count = boundaries(binary)
        elapsed = perf_counter() - built
        (work / 'asm').mkdir()
        mutations(work)
        print(f'build {built-start:.3f}s, {count} subprocess cases in {elapsed:.3f}s, 7 flow mutants rejected')
