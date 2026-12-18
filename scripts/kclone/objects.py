"""Specialize the private arena clone, also inlined by KProcess.finish."""
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import checked_source


def clone_source(words: int) -> str:
    return Path(__file__).with_name('Clone.form.in').read_text().format(words=words)


def clone_object(directory: Path, symbol: str, *, base: int, words: int) -> str:
    if not (0 <= base < 2**64 and base % 8 == 0 and 0 <= words <= (2**64 - base) // 8):
        raise ValueError('unaligned or wrapping arena')
    return checked_source(directory, symbol, clone_source(words), base=base)


def controls(directory: Path, base: int, words: int) -> None:
    # Match each of emit.lean's deliberate faults independently in Form.
    source = clone_source(words)
    for guard in ('M 16 3 5', 'M 17 4 5', 'M 18 0 3', 'M 19 1 4',
                  'M 20 2 20', 'M 21 2 21', 'M 5 3 5'):
        reg = guard.split()[1]
        bad = source.replace(guard, f'L {reg} 0')
        checked_source(directory, f'skip{reg}', bad, base=base)
    checked_source(directory, 'drop_store', source.replace('T 19 21', 'L 21 0'), base=base)


if __name__ == '__main__':
    out, gp, count, *opts = sys.argv[1:]
    clone_object(Path(out), 'form_kclone', base=int(gp), words=int(count))
    if opts == ['test']:
        controls(Path(out), int(gp), int(count))
