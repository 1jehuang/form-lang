"""Run with python3 scripts/kbuffer/check.py from an offline built checkout."""
import ctypes as C
import mmap
import os
from pathlib import Path
import random
import resource
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from form_objects import checked_mutants, checked_source

ROW = 272
SIZE = ROW * 65536
MAX = (1 << 64) - 1
PAGE = mmap.PAGESIZE
U = C.c_uint64
JOBS = {0: 'first', 1: 'second', 15: 'guarded', 65535: 'last_job'}


def build(d, gp):
    lib = ROOT / '.lake/build/lib/lean'
    if not all((lib / 'FormLang' / name).is_file() for name in
               ('Sys/ByteMem.olean', 'Backend/X64Reference.olean')):
        raise SystemExit('Build FormLang.Sys.ByteMem and FormLang.Backend.X64Reference locally first')
    env = dict(os.environ, LEAN_PATH=f'{d}:{lib}', TMPDIR=str(d))
    out = d / 'FormLang/Sys/KBuffer.olean'
    out.parent.mkdir(parents=True)
    # Lean resolves a package under a single root. Overlay only the new module.
    for folder in (Path("FormLang"), Path("FormLang/Sys")):
        for entry in (lib / folder).iterdir():
            if entry.name != "Sys" and not entry.name.startswith("KBuffer."):
                (d / folder / entry.name).symlink_to(entry)
    reference = d / 'reference'
    reference.mkdir()
    for opts in (['-o', out, 'FormLang/Sys/KBuffer.lean'],
                 ['--run', 'scripts/kbuffer/emit.lean', reference, str(gp)]):
        subprocess.run(['lean', *opts], cwd=ROOT, env=env, check=True)
    template = (HERE / 'Buffer.form.in').read_text()
    objects = []
    for job, symbol in JOBS.items():
        held = ROW * job // 8
        source = template.format(held=held, free=held + 1, payload=ROW * job + 16)
        checked_source(d, symbol, source, base=gp)
        objects.append(d / f'{symbol}.o')
    objects.extend(checked_mutants(d, 'first', {
        'overrun': ('L 19 256', 'L 19 257'),
        'no_refund': ('T 19 20', 'L 20 0'),
    }, base=gp))
    subprocess.run(['cc', '-shared', '-Wl,-z,noexecstack', '-o', 'buffer.so',
                    *objects], cwd=d, env=env, check=True)
    return C.CDLL(str(d / 'buffer.so'))


def guards(lib, arena, gp):
    # Job 15 metadata ends at a page boundary. Even a discarded payload
    # load on rejection faults. Also guard the byte after the final row.
    if PAGE != 4096:
        raise RuntimeError('requires 4 KiB pages')
    protect = C.CDLL(None, use_errno=True).mprotect
    protect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]
    for fn, edge, off in [(lib.guarded, PAGE, 0), (lib.last_job, SIZE, 256)]:
        fn.argtypes = [U, U, U]
        fn.restype = U
        if protect(gp + edge, PAGE, 0):
            raise OSError(C.get_errno(), 'mprotect')
        try:
            header = PAGE + edge - (16 if off == 0 else ROW)
            for args in ((0, 256, 0), (1, 256, 1), (2, off, 0), (1, off, 256)):
                struct.pack_into('<QQ', arena, header, 9, 10)
                if fn(*args) or fn(0, off, 0) or fn(1, off, 0):
                    raise AssertionError('invalid or disabled call succeeded')
                if struct.unpack_from('<QQ', arena, header) != (0, 19):
                    raise AssertionError('incorrect refund')
        finally:
            if protect(gp + edge, PAGE, mmap.PROT_READ | mmap.PROT_WRITE):
                raise OSError(C.get_errno(), 'restore')
    print('24 protected-page calls passed')


def test(lib, arena):
    rng = random.Random(2047)
    indices = (0, 1, 65535)
    slots = {i: PAGE + ROW*i for i in indices}
    want = bytearray(arena[:])
    calls = 0

    def reset(i, held=53, free=MAX-53):
        p = slots[i]
        data = struct.pack('<QQ', held, free) + rng.randbytes(256)
        arena[p:p+ROW] = want[p:p+ROW] = data

    def call(i, op, off, v, symbol=None):
        nonlocal calls
        fn = getattr(lib, symbol or JOBS[i])
        fn.argtypes = [U, U, U]
        fn.restype = U
        p = slots[i]
        held, free = struct.unpack_from('<QQ', want, p)
        ret = 0
        if held:
            if off < 256 and (op == 0 or (op == 1 and v < 256)):
                addr = p + 16 + off
                if op:
                    want[addr] = v
                ret = want[addr] + 1
            else:
                struct.pack_into('<QQ', want, p, 0, free+held)
        got = fn(op, off, v)
        calls += 1
        if got != ret or any(arena[q:q+ROW] != want[q:q+ROW] for q in slots.values()):
            raise AssertionError((symbol, i, op, off, v, got, ret))

    for i in indices:
        reset(i)
    for i in indices:
        for off in range(256):
            call(i, 0, off, MAX)
            call(i, 1, off, 255-off)
            call(i, 0, off, 0)
        for field in (256, 257, 1 << 63, MAX-15, MAX):
            for args in ((0, field, 0), (1, field, 255), (1, 255, field), (field, 7, 1), (2, 0, 0)):
                reset(i)
                call(i, *args)
                call(i, 1, 0, 19)
                call(i, 0, 255, 0)
                call(i, *args)
        for _ in range(300):
            reset(i, MAX, 0)
            call(i, rng.choice([0, 1, rng.getrandbits(64)]),
                 rng.choice([rng.randrange(256), rng.getrandbits(64)]), rng.getrandbits(64))
    if arena[:] != want:
        raise AssertionError('arena or sentinel corruption')
    for symbol, i, args in [('overrun', 0, (1, 256, 99)), ('no_refund', 0, (2, 0, 0)),
                            ('second', 0, (1, 5, 78))]:
        reset(0)
        reset(1)
        try:
            call(i, *args, symbol=symbol)
        except AssertionError:
            continue
        raise AssertionError(f'undetected control: {symbol}')
    print(f'KBuffer: {calls-3} native calls passed, 3 bad implementations rejected')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp, mmap.mmap(-1, SIZE+2*PAGE) as arena:
        gp = C.addressof(C.c_char.from_buffer(arena)) + PAGE
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        lib = build(Path(tmp), gp)
        guards(lib, arena, gp)
        test(lib, arena)
