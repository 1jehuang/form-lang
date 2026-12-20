"""Form-evaluated references for scripts/kowned/run.sh (replaces Emit.lean).

issueI / revokeI: mapB i (lo i) (root i) (limit-1) ... kmeW_{p,d}_0, which
KOwnedMapEmit.kme_img_{p,d} prove equal to kaAsm (compile (komProgramG ...))
for all parameters (komCode i put), at GP 0x10000000.

usage: python3 -B scripts/kowned/reference.py DIR
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kobj'))
from formref import image, nat_lit, write_all  # noqa: E402


def main() -> None:
    d = Path(sys.argv[1])
    jobs = []
    for i in range(4):
        n = nat_lit(i)
        for name, t in (('issue', 'p'), ('revoke', 'd')):
            ws = image('KOwnedMapEmit', f'mapB (kaBin {n}) (kaBin (komLo {n})) (kaBin (komRoot {n})) '
                                        f'kaM1N nz nz nz kmeW_{t}_0')
            jobs.append((f'{name}{i}', ws, 0x10000000))
    write_all(d, jobs)


if __name__ == '__main__':
    main()
