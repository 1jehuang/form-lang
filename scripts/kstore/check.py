"""Offline Linux x86-64 check. Run python3 scripts/kstore/check.py."""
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

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from form_objects import checked_mutants
from kstore.objects import checked_store

SIZE = 256 * 64 * 8
MAX = (1 << 64) - 1
U = C.c_uint64
CAPS = {'first': (0, 64, True), 'short': (1, 13, True),
        'readonly': (1, 13, False), 'empty': (2, 0, True), 'last': (255, 64, True)}


class Reply(C.Structure):
    _fields_ = [('success', U), ('value', U)]


def build(d, gp):
    lib = ROOT / '.lake/build/lib/lean'
    for dep in ['Sys/Exec', 'Backend/X64Reference']:
        if not (lib / 'FormLang' / (dep + '.olean')).is_file():
            raise SystemExit(f'Need local compiled FormLang/{dep}')
    # Overlay only our new module, without touching shared Lake outputs.
    out = d / 'FormLang/Sys/KStore.olean'
    out.parent.mkdir(parents=True)
    for folder in ('FormLang', 'FormLang/Sys'):
        for entry in (lib / folder).iterdir():
            if entry.name != 'Sys' and not entry.name.startswith('KStore.'):
                (d / folder / entry.name).symlink_to(entry)
    env = dict(os.environ, LEAN_PATH=f'{d}:{lib}', TMPDIR=str(d))
    reference = d / 'reference'
    reference.mkdir()
    for args in (['-DwarningAsError=true', '-o', out, 'FormLang/Sys/KStore.lean'],
                 ['--run', 'scripts/kstore/emit.lean', reference, str(gp)]):
        subprocess.run(['lean', *args], cwd=ROOT, env=env, check=True)
    objects = []
    for name, grant in CAPS.items():
        checked_store(d, 'ks_' + name, *grant, base=gp)
        objects.append(d / f'ks_{name}.o')
    objects.extend(checked_mutants(d, 'ks_short', {
        'ks_owner': ('M 20 18 0', 'L 20 0'),
        'ks_limit': ('L 18 13', 'L 18 14'),
        'ks_peer': ('L 18 64', 'L 18 0'),
        'ks_drop': ('T 18 3', 'L 18 0'),
    }, base=gp))
    subprocess.run(['cc', '-shared', '-Wl,-z,noexecstack', '-o', 'store.so',
                    *objects], cwd=d, env=env, check=True)
    return C.CDLL(str(d / 'store.so'))


def check(lib, arena, gp):
    rng = random.Random(914)
    want = bytearray(rng.randbytes(SIZE))
    arena[:] = want
    protect = C.CDLL(None, use_errno=True).mprotect
    protect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]

    def permission(bits):
        if protect(gp, SIZE, bits):
            raise OSError(C.get_errno(), 'mprotect')

    def call(name, owner, off, op, data, mutant=None):
        tenant, limit, writable = CAPS[name]
        fn = getattr(lib, 'ks_' + (mutant or name))
        fn.argtypes = [U] * 4
        fn.restype = Reply
        valid = owner == tenant and off < limit and (op == 0 or (op == 1 and writable))
        value = 0
        if valid:
            p = (tenant * 64 + off) * 8
            if op == 0:
                value, = struct.unpack_from('<Q', want, p)
            else:
                struct.pack_into('<Q', want, p, data)
        # Fault even on a discarded load for denied requests, or a silent
        # store on reads. Mutants run unguarded to observe their errors.
        if not mutant:
            permission(0 if not valid else (mmap.PROT_READ | (mmap.PROT_WRITE if op else 0)))
        try:
            got = fn(owner, off, op, data)
        finally:
            permission(mmap.PROT_READ | mmap.PROT_WRITE)
        if (got.success, got.value) != (int(valid), value) or arena[:] != want:
            raise AssertionError((name, owner, off, op, data, got.success, got.value, valid, value))

    count = 0
    for name, (tenant, limit, _) in CAPS.items():
        for off in range(64):
            call(name, tenant, off, 0, MAX)
            for data in (MAX, 0, rng.getrandbits(64)):
                call(name, tenant, off, 1, data)
                call(name, tenant, off, 0, 0)
            count += 7
        for owner in {0, tenant, 1, 2, 255, 256, (1 << 32) + tenant, MAX}:
            for off in (0, 12, limit, 63, 64, 1 << 32, 1 << 61, 1 << 63, MAX):
                for op in (0, 1, 2, (1 << 32) + 1, MAX):
                    call(name, owner, off, op, rng.getrandbits(64))
                    count += 1
    controls = [('short', 'owner', 0, 0, 0), ('short', 'limit', 1, 13, 1),
                ('short', 'peer', 1, 0, 0), ('short', 'drop', 1, 0, 1),
                ('readonly', 'short', 1, 0, 1)]
    for name, mutant, owner, off, op in controls:
        saved = want[:]
        try:
            call(name, owner, off, op, 54321, mutant)
        except AssertionError:
            arena[:] = want[:] = saved
            continue
        raise AssertionError(f'undetected mutant: {mutant}')
    print(f'KStore: {count} native calls passed, {len(controls)} mutants rejected')


if __name__ == '__main__':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp, mmap.mmap(-1, SIZE) as arena:
        gp = C.addressof(C.c_char.from_buffer(arena))
        check(build(Path(tmp), gp), arena, gp)
