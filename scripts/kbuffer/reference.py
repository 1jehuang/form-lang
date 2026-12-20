"""Write DIR/<symbol>.{bin,o} KBuffer fixture references evaluated in Form.

Replaces the legacy Lean scripts/kbuffer/emit.lean. Each job image is the
normal form of kbeBin J (FormLang/KBufferEmit.form), which kbe_sound proves
equal to kaAsm (kbCode (val J)), the Form port of KBuffer.code. Like
emit.lean, overrun and no_refund replace one instruction of job 0 by another
of the same length (both rows from Form kaEncB). Each .o is kpoObj sym img GP.

usage: python3 -B scripts/kbuffer/reference.py DIR GP
"""
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_reference import bl_term, copy_sources, ev, nat, obj, row, swap_rows, to_bytes, words  # noqa: E402

IMPORTS = ('KBufferEmit', 'KProcessObj')
JOBS = {'first': 'kbeJ_first', 'second': 'kbeJ_second', 'guarded': 'kbeJ_guarded', 'last_job': 'kbeJ_lastjob'}
r = nat
MUTANTS = {
    'overrun': (f'li {r(19)} {nat(256)}', f'li {r(19)} {nat(257)}'),
    'no_refund': (f'st {r(19)} {r(20)}', f'li {r(20)} {nat(0)}'),
}


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit('usage: reference.py DIR GP')
    out, gp = Path(sys.argv[1]), int(sys.argv[2])
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=6) as pool:
        copy_sources(tmp)
        images = dict(zip(JOBS, pool.map(
            lambda s: (f'(kbeBin {JOBS[s]})', to_bytes(words(ev(tmp, IMPORTS, f'Kx_{s}', f'kbeBin {JOBS[s]}', 'BL')))),
            JOBS)))
        rows = pool.map(lambda kv: [row(tmp, IMPORTS, f'Kr_{kv[0]}_{i}', b) for i, b in enumerate(kv[1])],
                        MUTANTS.items())
        for sym, (old, new) in zip(MUTANTS, rows):
            img = swap_rows(images['first'][1], old, new, sym)
            images[sym] = (bl_term(img), img)
        objs = pool.map(lambda kv: obj(tmp, IMPORTS, kv[0], kv[1][0], gp), images.items())
        for (sym, (_, data)), o in zip(images.items(), objs):
            (out / f'{sym}.bin').write_bytes(data)
            (out / f'{sym}.o').write_bytes(o)


if __name__ == '__main__':
    main()
