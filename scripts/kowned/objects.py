"""Specialize KOwnedMap by trusted process and operation."""
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import checked_source

HERE = Path(__file__).resolve().parent


def owned_object(directory: Path, symbol: str, *, base: int, slot: int, put: bool) -> str:
    if slot not in range(4):
        raise ValueError('KOwnedMap slot out of range')
    lo = 64 + 8 * (slot // 2)
    update = HERE / ('Issue.form' if put else 'Revoke.form')
    source = (HERE / 'OwnedMap.form.in').read_text().format(
        slot=slot, root=8 + 4 * slot, lo=lo, last=lo + 7, end=lo + 8,
        expected_frame=5 if put else 2, expected_owner=5 if put else 18,
        update=update.read_text())
    return checked_source(directory, symbol, source, base=base)


if __name__ == '__main__':
    for i in range(4):
        for name, put in [('issue', True), ('revoke', False)]:
            owned_object(Path(sys.argv[1]), f'{name}{i}', base=0x10000000, slot=i, put=put)
