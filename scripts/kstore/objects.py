"""Form source for the standalone, journal and process KStore fixtures."""
from pathlib import Path

from form_objects import checked_source

HERE = Path(__file__).resolve().parent


def checked_store(directory: Path, symbol: str, owner: int, limit: int, writable: bool,
                  *, base: int = 0) -> str:
    """Specialize one trusted grant and require the corresponding Lean object."""
    if not (0 <= owner < 256 and 0 <= limit <= 64):
        raise ValueError('invalid KStore grant')
    write = (HERE / 'Write.form').read_text() if writable else 'A 0'
    source = (HERE / 'Store.form.in').read_text().format(
        owner=owner, limit=limit, row=64 * owner, write=write)
    # The default register homes already return r16:r2 in RAX:RDX.
    return checked_source(directory, symbol, source, base=base)
