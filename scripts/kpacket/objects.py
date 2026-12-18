"""Form source for the standalone and process KPacket fixtures."""
from pathlib import Path

from form_objects import checked_source

TEMPLATE = Path(__file__).with_name('Packet.form.in')


def checked_packet(directory: Path, symbol: str, src: int, dst: int, limit: int,
                   *, base: int = 0) -> str:
    """Specialize a trusted channel by byte offsets and min(1500, src size, dst size)."""
    if not 0 <= limit <= 1500:
        raise ValueError('invalid KPacket limit')
    source = TEMPLATE.read_text().format(src=src, dst=dst, limit=limit)
    return checked_source(directory, symbol, source, base=base)
