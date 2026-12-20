"""Form-evaluated references for scripts/kclone/run.sh (replaces emit.lean).

form_kclone: mapB cap ... kceW_clone_0, which KCloneEmit.kce_img_clone proves
equal to kaAsm (kcCode cap) for every cap. Controls mirror emit.lean: skipR
turns the guarding `sub R a b` rows into `li R 0`, drop_store turns
`st 19 21` into `li 21 0`.

usage: python3 -B scripts/kclone/reference.py DIR GP WORDS [test]
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kobj'))
from formref import LI, ST, SUB, image, numeral_lsb, rows, write_all  # noqa: E402


def main() -> None:
    out, base, words, *opts = sys.argv[1:]
    gp, cap = int(base), int(words)
    if not (gp % 8 == 0 and gp < 2**64 and gp + 8 * cap <= 2**64):
        sys.exit('unaligned or wrapping arena')
    d = Path(out)
    ws = image('KCloneEmit', f'mapB {numeral_lsb(cap)} nz nz nz nz nz nz kceW_clone_0')
    jobs = [('form_kclone', ws, gp)]
    if opts != ['test']:
        return write_all(d, jobs)
    for r in (16, 17, 18, 19, 20, 21, 5):
        def skip(row, r=r):
            op, rd, a, b = row
            if op == SUB and rd == r and a != 18 and (rd != 5 or b == 5) and (rd < 20 or a == 2):
                return [LI, rd, 0, 0]
        jobs.append((f'skip{r}', rows(ws, skip), gp))
    jobs.append(('drop_store', rows(ws, lambda row: [LI, 21, 0, 0] if row == [ST, 19, 21, 0] else None), gp))
    write_all(d, jobs)


if __name__ == '__main__':
    main()
