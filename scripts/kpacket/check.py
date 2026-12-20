"""Offline Linux x64 regression. Run from a built checkout."""
import ctypes as C
import mmap
import os
from pathlib import Path
import random
import resource
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from form_objects import checked_mutants
from kpacket.objects import checked_packet

PAGE = 4096
MAX = 2**64 - 1
FORWARD = ('forward_packet', 2*PAGE-1501, 4*PAGE-1503, 1500)
REVERSE = ('reverse_packet', 4*PAGE-257, 2*PAGE-257, 257)
ROUTES = (FORWARD, REVERSE, ('small_src', *FORWARD[1:3], 13), ('small_dst', *FORWARD[1:3], 19))


PROVED = ('kpf_sound_forward', 'kpf_sound_reverse', 'kpf_sound_smallsrc', 'kpf_sound_smalldst')


def form_check(d):
    """The reference images are proved: kpf_sound_* tie each to kaAsm (kpCode ...)."""
    out = subprocess.run(['./form', '--check', 'FormLang/KPacketFixture.form'], cwd=ROOT,
                         capture_output=True, text=True)
    if out.returncode or any(f'checked {t} by term\n' not in out.stdout for t in PROVED) \
            or 'axioms:' in out.stdout:
        raise SystemExit('KPacketFixture.form did not check: ' + out.stdout[-2000:] + out.stderr)
    # Data mutant: one wrong word in the parametric image breaks kpe_img_t.
    mut = d / 'mutant'
    mut.mkdir()
    for src in (ROOT / 'FormLang').glob('*.form'):
        try:
            (mut / src.name).write_bytes(src.read_bytes())
        except FileNotFoundError:  # other agents' scratch files may vanish
            pass
    emit = mut / 'KPacketEmit.form'
    old = 'def kpeW_t_4 : WEL := (wcons (wk kpeC7) '
    text = emit.read_text()
    if text.count(old) != 1:
        raise SystemExit('mutant site missing')
    emit.write_text(text.replace(old, 'def kpeW_t_4 : WEL := (wcons (wk kpeC8) '))
    bad = subprocess.run(['./form', '--check', str(mut / 'KPacketFixture.form')], cwd=ROOT,
                         capture_output=True, text=True)
    if bad.returncode == 0 or 'declaration kpe_img_t failed type checking' not in bad.stdout + bad.stderr:
        raise SystemExit('KPacketEmit data mutant was not rejected at kpe_img_t')
    print('KPacketFixture: 4 images proved, data mutant rejected at kpe_img_t')


def build(d, gp):
    form_check(d)
    reference = d / 'reference'
    reference.mkdir()
    subprocess.run([sys.executable, '-B', str(HERE / 'reference.py'), str(reference), str(gp)],
                   check=True)
    env = dict(os.environ, TMPDIR=str(d))
    objects = []
    for route in ROUTES:
        checked_packet(d, *route, base=gp)
        objects.append(d / f'{route[0]}.o')
    objects.extend(checked_mutants(d, 'forward_packet', {
        'ignore_send': ('M 18 17 2', 'L 18 0'),
        'ignore_receive': ('M 18 17 3', 'L 18 0'),
        'ignore_truncation': ('M 18 0 1', 'L 18 0'),
        'wrong_owner': (f'L 21 {FORWARD[2]}', 'L 21 4096'),
        'short_copy': ('M 0 0 17', 'L 0 0'),
        'stray_read': ('M 19 1 0', 'A 1 8 19 2 0'),
    }, base=gp))
    subprocess.run(['cc', '-shared', '-Wl,-z,noexecstack', '-o', 'packet.so',
                    *objects], cwd=d, env=env, check=True)
    return C.CDLL(str(d / 'packet.so'))


def call(lib, sym, args):
    fn = getattr(lib, sym)
    fn.argtypes = [C.c_uint64]*4
    fn.restype = C.c_uint64
    return fn(*args)


def test(lib, arena):
    rng = random.Random(104)
    initial = rng.randbytes(len(arena))

    def check(route, args, mutant=None):
        sym, src, dst, limit = route
        n, actual, send, receive = args
        arena[:] = initial
        want = bytearray(initial)
        ret = 0
        if n == actual and 0 < n <= min(limit, send, receive):
            want[dst:dst+n] = initial[src:src+n]
            ret = n
        got = call(lib, mutant or sym, args)
        if ret != got or arena[:] != want:
            raise AssertionError((sym, mutant, args, ret, got))

    cases = 0
    for route in ROUTES:
        for n in [*range(route[3]+2), 4096, 2**63, MAX-1, MAX]:
            for args in ((n,n,n,n), (n,n,MAX,MAX), (n,n,max(0,n-1),MAX),
                         (n,n,MAX,max(0,n-1)), (n,(n+1)&MAX,MAX,MAX),
                         (n,(n-1)&MAX,MAX,MAX)):
                check(route, args)
                cases += 1
    for mutant, args in [('ignore_send', (9,9,8,9)), ('ignore_receive', (9,9,9,8)),
                         ('ignore_truncation', (9,8,9,9)), ('wrong_owner', (9,)*4),
                         ('short_copy', (9,)*4)]:
        try:
            check(FORWARD, args, mutant)
        except AssertionError:
            continue
        raise AssertionError(f'undetected mutant: {mutant}')
    print(f'{cases} native calls matched status and entire arena, 5 mutants detected')


def protected(lib, gp):
    # Isolate expected faults. All pages inaccessible on rejection. On success
    # only source (read-only) and destination are accessible, ending at guards.
    for sym, args, expected in [('forward_packet', (9,9,0,9), 0),
                                ('forward_packet', (9,9,9,0), 0),
                                ('forward_packet', (9,8,9,9), 0),
                                ('forward_packet', (MAX,)*4, 0),
                                ('reverse_packet', (257,)*4, 257),
                                ('stray_read', (9,9,0,9), None)]:
        pid = os.fork()
        if not pid:
            protect = C.CDLL(None).mprotect
            protect.argtypes = [C.c_void_p, C.c_size_t, C.c_int]
            for page in range(5):
                mode = {1: 3, 3: 1}.get(page, 0) if expected else 0
                if protect(gp+page*PAGE, PAGE, mode):
                    os._exit(2)
            os._exit(0 if call(lib, sym, args) == expected else 1)
        rc = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
        if rc != (-signal.SIGSEGV if expected is None else 0):
            raise AssertionError((sym, args, rc))
    print('5 protected-page calls passed, stray-load mutant faulted as expected')


if __name__ == '__main__':
    if mmap.PAGESIZE != PAGE or os.uname().machine != 'x86_64':
        raise SystemExit('requires Linux x86_64 with 4 KiB pages')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp, mmap.mmap(-1, 5*PAGE) as arena:
        gp = C.addressof(C.c_char.from_buffer(arena))
        lib = build(Path(tmp), gp)
        test(lib, arena)
        protected(lib, gp)
