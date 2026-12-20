"""Write DIR/<symbol>.bin, .o and the phase lists, evaluated in Form.

Replaces the legacy Lean scripts/kjournal/emit.lean. Each phase image is the
normal form of kaAsm (compile (jProg p)) (FormLang/KJournal.form, the program
kj_spec proves), ks_write is kaAsm (ksCode 255 64 yes) (KStoreStmt.form,
proved by KStore.form), and the transaction and recovery lists are the
normal forms of jTx and jRecovery. Like emit.lean, kj_drop and kj_wrong
replace one instruction of the replay code by another of the same length
(both rows from Form kaEncB). Each .o is kpoObj sym img GP.

usage: python3 -B scripts/kjournal/reference.py DIR GP
"""
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_reference import (bl_term, copy_sources, ev, nat, obj, row, swap_rows,  # noqa: E402
                            to_bytes, unary_list)

IMPORTS = ('KJournal', 'KStoreEmit')
OBJ = ('KProcessObj',)  # KProcessObj and KJournal share a theorem name
SYMBOL = {'phAddr': 'kj_address', 'phData': 'kj_data', 'phPub': 'kj_publish',
          'phReplay': 'kj_replay', 'phClear': 'kj_clear'}
r = nat
MUTANTS = {
    'kj_drop': (f'st {r(19)} {r(21)}', f'li {r(19)} {nat(0)}'),
    'kj_wrong': (f'ld {r(19)} {r(18)}', f'li {r(19)} {nat(1)}'),
}


def phases(tmp: str, decl: str) -> list[str]:
    toks = re.findall(r'[A-Za-z0-9_]+', ev(tmp, IMPORTS, f'Kl_{decl}', decl, 'JL'))
    return [SYMBOL[t] for t in toks if t in SYMBOL]


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit('usage: reference.py DIR GP')
    out, gp = Path(sys.argv[1]), int(sys.argv[2])
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(max_workers=6) as pool:
        copy_sources(tmp)
        tx, rec = pool.map(lambda d: phases(tmp, d), ('jTx', 'jRecovery'))
        terms = {sym: f'kaAsm (compile (jProg {p}))' for p, sym in SYMBOL.items()}
        terms['ks_write'] = f'kaAsm (ksCode {nat(255)} ks64 yes)'
        images = dict(zip(terms, pool.map(
            lambda s: to_bytes(unary_list(ev(tmp, IMPORTS, f'Kx_{s}', terms[s], 'NList'))), terms)))
        rows = pool.map(lambda kv: [row(tmp, IMPORTS, f'Kr_{kv[0]}_{i}', b) for i, b in enumerate(kv[1])],
                        MUTANTS.items())
        for sym, (old, new) in zip(MUTANTS, rows):
            images[sym] = swap_rows(images['kj_replay'], old, new, sym)
        objs = pool.map(lambda kv: obj(tmp, OBJ, kv[0], bl_term(kv[1]), gp), images.items())
        for (sym, data), o in zip(images.items(), objs):
            (out / f'{sym}.bin').write_bytes(data)
            (out / f'{sym}.o').write_bytes(o)
    (out / 'transaction').write_text(' '.join(tx))
    (out / 'recovery').write_text(' '.join(rec))


if __name__ == '__main__':
    main()
