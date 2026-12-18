"""Supervisor bindings. Keep the layout synchronized with the link assertions."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from kclone.objects import clone_object
from kowned.objects import owned_object
from kpacket.objects import checked_packet
from kproc.objects import process_object
from kstore.objects import checked_store


def build(directory: Path) -> None:
    # Identity-map word indices for the clone, byte addresses for the channel.
    clone_object(directory, 'clone_arena', base=0, words=0x200000 // 8)
    checked_store(directory, 'store_parent', 0, 64, True, base=0x180000)
    checked_store(directory, 'store_child', 1, 64, True, base=0x180000)
    checked_packet(directory, 'send_child', 273 * 4096 + 256, 263 * 4096 + 264, 8)
    for op in ('stage', 'finish', 'exit', 'reap', 'ready'):
        process_object(directory, f'proc_{op}', base=0x1b0000, slot=1, op=op)
    for name, slot, put in [('parent', 0, True), ('child', 1, True), ('drop', 1, False)]:
        owned_object(directory, f'frame_{name}', base=0x1c0000, slot=slot, put=put)


if __name__ == '__main__':
    build(Path(sys.argv[1]))
