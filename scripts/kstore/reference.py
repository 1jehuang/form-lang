"""Form-evaluated references for scripts/kstore/check.py (replaces emit.lean).

ks_*: mapB (64*owner) owner limit ... kseW_{w,r}_0, which KStoreEmit.kse_img_{w,r}
prove equal to kaAsm (compile (ksSyscallG base owner limit writable)) for all
parameters (ksCode owner limit writable). Controls mirror emit.lean's row faults.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kobj'))
from formref import LI, ST, SUB, image, numeral_lsb, rows, write_all  # noqa: E402

GRANTS = {'ks_first': (0, 64, True), 'ks_short': (1, 13, True), 'ks_readonly': (1, 13, False),
          'ks_empty': (2, 0, True), 'ks_last': (255, 64, True)}


def store_image(owner: int, limit: int, writable: bool) -> list[int]:
    t = 'w' if writable else 'r'
    return image('KStoreEmit', f'mapB (kaBin (ksBase {numeral_nat(owner)})) {numeral_lsb(owner)} '
                               f'{numeral_lsb(limit)} nz nz nz nz kseW_{t}_0')


def numeral_nat(k: int) -> str:
    out = 'zero'
    for _ in range(k):
        out = f'(succ {out})'
    return out


def emit(directory: Path, gp: int) -> None:
    jobs = []
    for sym, grant in GRANTS.items():
        ws = store_image(*grant)
        jobs.append((sym, ws, gp))
        if sym == 'ks_short':
            short = ws
    def swap(old, new):
        return lambda row: new if row == old else None
    for sym, old, new in [('ks_owner', [SUB, 20, 18, 0], [LI, 20, 0, 0]),
                          ('ks_limit', [LI, 18, 13, 0], [LI, 18, 14, 0]),
                          ('ks_peer', [LI, 18, 64, 0], [LI, 18, 0, 0]),
                          ('ks_drop', [ST, 18, 3, 0], [LI, 18, 0, 0])]:
        jobs.append((sym, rows(short, swap(old, new)), gp))
    write_all(directory, jobs)


if __name__ == '__main__':
    emit(Path(sys.argv[1]), int(sys.argv[2]))
