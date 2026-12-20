"""Offline Linux x86-64 regression. No persistent input or shared build writes."""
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
from kstore.objects import checked_store

WORDS = 256 * 64
HOME = WORDS * 8
SIZE = HOME + 24
MAX = 2**64 - 1
U = C.c_uint64


class Reply(C.Structure):
    _fields_ = [('success', U), ('value', U)]


PROVED = ('kj_spec', 'kj_compiled_prefix', 'kj_retry', 'kj_old_or_new', 'kj_committed',
          'kj_completed', 'kj_kstore_recovery')


def form_check(d):
    """The phase images are normal forms of jProg, the programs kj_spec proves."""
    out = subprocess.run(['./form', '--check', 'FormLang/KJournal.form'], cwd=ROOT,
                         capture_output=True, text=True)
    if out.returncode or 'axioms:' in out.stdout or \
            any(f'checked {t} by term\n' not in out.stdout for t in PROVED):
        raise SystemExit('KJournal.form did not check: ' + out.stdout[-2000:] + out.stderr)
    # Data mutant: swapping the replay store operands breaks kj_spec_replay.
    mut = d / 'mutant'
    mut.mkdir()
    for src in (ROOT / 'FormLang').glob('*.form'):
        try:
            (mut / src.name).write_bytes(src.read_bytes())
        except FileNotFoundError:  # other agents' scratch files may vanish
            pass
    journal = mut / 'KJournal.form'
    text = journal.read_text()
    if '(sbasic (st kc19 kj21))' not in text:
        raise SystemExit('mutant site missing')
    journal.write_text(text.replace('(sbasic (st kc19 kj21))', '(sbasic (st kj21 kc19))'))
    bad = subprocess.run(['./form', '--check', str(journal)], cwd=ROOT, capture_output=True, text=True)
    if bad.returncode == 0 or 'declaration kj_spec_replay failed type checking' not in bad.stdout + bad.stderr:
        raise SystemExit('KJournal data mutant was not rejected at kj_spec_replay')
    print('KJournal: proofs checked, data mutant rejected at kj_spec_replay')


def build(d, gp):
    form_check(d)
    env = dict(os.environ, TMPDIR=str(d))
    reference = d / 'reference'
    reference.mkdir()
    subprocess.run([sys.executable, '-B', str(HERE / 'reference.py'), str(reference), str(gp)],
                   check=True)
    address, payload, valid = WORDS, WORDS + 1, WORDS + 2
    record = (HERE / 'Record.form.in').read_text()
    marker = (HERE / 'Marker.form.in').read_text()
    replay = (HERE / 'Replay.form.in').read_text()
    phases = {
        'kj_address': record.format(slot=address, arg=0),
        'kj_data': record.format(slot=payload, arg=1),
        'kj_publish': marker.format(valid=valid, value=1),
        'kj_replay': replay.format(valid=valid, address=address, payload=payload),
        'kj_clear': marker.format(valid=valid, value=0),
    }
    tx = (reference / 'transaction').read_text().split()
    rec = (reference / 'recovery').read_text().split()
    if tx != list(phases) or rec != tx[3:]:
        raise AssertionError('protocol changed')
    for symbol, source in phases.items():
        checked_source(d, symbol, source, base=gp)
    checked_store(d, 'ks_write', 255, 64, True, base=gp)
    objects = [d / f'{name}.o' for name in tx + ['ks_write']]
    objects.extend(checked_mutants(d, 'kj_replay', {
        'kj_drop': ('T 19 21', 'L 19 0'),
        'kj_wrong': ('R 19 18', 'L 19 1'),
    }, base=gp))
    subprocess.run(['cc', '-shared', '-Wl,-z,noexecstack', '-o', 'journal.so',
                    *objects], cwd=d, env=env, check=True)
    return C.CDLL(str(d / 'journal.so')), tx, rec


def check(d, fd, disk):
    lib, tx, rec = build(d, C.addressof(C.c_char.from_buffer(disk)))
    for name in tx + ['kj_drop', 'kj_wrong']:
        fn = getattr(lib, name)
        fn.argtypes = [U, U]
        fn.restype = None
    lib.ks_write.argtypes = [U] * 4
    lib.ks_write.restype = Reply

    def persist():
        disk.flush()
        os.fsync(fd)

    def seed(image):
        disk[:] = image
        persist()

    def run(phases, w=0, v=0):
        # Each prefix runs in a fresh process. Discard inherited page mappings
        # before entry. Kernel page cache survives: this is not a power loss.
        pid = os.fork()
        if not pid:
            try:
                disk.madvise(mmap.MADV_DONTNEED)
                for name in phases:
                    getattr(lib, name)(w, v)
                    persist()
            except BaseException:
                os._exit(1)
            os._exit(0)
        if os.waitpid(pid, 0)[1] != 0:
            raise AssertionError(('native worker failed', phases))
        return os.pread(fd, SIZE, 0)

    def verify(expected, got, where):
        if got != expected:
            raise AssertionError((where, 'unexpected file contents'))

    rng = random.Random(1701)
    count = 0
    for w, v in [(0, MAX), (63, 0), (64, 2**63), (WORDS - 1, rng.getrandbits(64))]:
        old = rng.randbytes(HOME)
        new = bytearray(old)
        struct.pack_into('<Q', new, w * 8, v)
        # Stale scratch deliberately includes an out-of-range address.
        initial = old + struct.pack('<QQQ', MAX, v ^ MAX, 0)
        if w == WORDS - 1:
            # Independent native KStore call on a disposable, unjournaled seed.
            seed(initial)
            reply = lib.ks_write(255, 63, 1, v)
            if (reply.success, reply.value) != (1, 0):
                raise AssertionError('KStore rejected valid write')
            verify(new + initial[HOME:], disk[:], 'native KStore')
        for n in range(6):
            seed(initial)
            image = run(tx[:n], w, v)
            log = struct.pack('<QQQ', w if n else MAX, v if n >= 2 else v ^ MAX,
                              int(3 <= n < 5))
            verify((new if n >= 4 else old) + log, image, ('prefix', n))
            cuts = [image]
            if n in (0, 1, 3):
                # Arbitrary damage to just the currently issued non-marker word.
                torn = bytearray(image)
                struct.pack_into('<Q', torn, {0: HOME, 1: HOME+8, 3: w*8}[n], rng.getrandbits(64))
                cuts.append(torn)
            for cut in cuts:
                want = (new if n >= 3 else old) + cut[HOME:HOME+16] + bytes(8)
                for k in range(3):
                    if k or cut is not image:
                        seed(cut)
                    if k:
                        run(rec[:k])
                    verify(want, run(rec), ('restart', w, n, k))
                    count += 1
                if 3 <= n < 5:
                    torn = bytearray(cut)
                    struct.pack_into('<Q', torn, w*8, v ^ MAX)
                    seed(torn)
                    verify(want, run(rec), ('torn recovery', w, n))
                    count += 1

    # Each control must produce an observable wrong home image, not just
    # different scratch. Never expose an invalid committed address to native code.
    for bad in (['kj_drop', 'kj_clear'], ['kj_wrong', 'kj_clear'], ['kj_clear', 'kj_replay']):
        seed(initial)
        run(tx[:3], w, v)
        run(bad)
        if run(rec)[:HOME] == new:
            raise AssertionError(('missed faulty replay', bad))
    seed(initial)
    run(['kj_address', 'kj_publish'], w, v)
    if run(rec)[:HOME] in (old, new):
        raise AssertionError('missed missing payload barrier')
    print(f'KJournal: {count} recovery cases, native KStore comparison, 4 negative controls passed')


if __name__ == '__main__':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp, tempfile.TemporaryFile(dir=tmp) as file:
        file.truncate(SIZE)
        with mmap.mmap(file.fileno(), SIZE, flags=mmap.MAP_SHARED) as disk:
            check(Path(tmp), file.fileno(), disk)
