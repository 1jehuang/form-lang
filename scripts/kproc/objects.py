"""Specialize KProcess actions and scheduler queries for a supervisor slot."""
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import checked_source
from kclone.objects import clone_source

HERE = Path(__file__).resolve().parent
PHASE = {'stage': 0, 'finish': 1, 'exit': 2, 'reap': 3}


def process_source(slot: int, op: str) -> str:
    if slot not in range(4) or op not in (*PHASE, 'ready'):
        raise ValueError('invalid KProcess slot or operation')
    record = 80 + 4 * slot
    fields = dict(ready=record, phase=record + 1, generation=record + 2, status=record + 3)
    if op == 'finish':
        dst = 136 + 8 * slot
        fields.update(dst=dst, end=dst + 8, clone=clone_source(168))
    action = (HERE / f'{op.title()}.form.in').read_text().format(**fields)
    if op == 'ready':
        return action
    return (HERE / 'Guard.form.in').read_text().format(
        required=PHASE[op], limit=2**64 - (2 if op == 'stage' else 1), action=action, **fields)


def process_object(directory: Path, symbol: str, *, base: int, slot: int, op: str) -> str:
    return checked_source(directory, symbol, process_source(slot, op), base=base)


if __name__ == '__main__':
    directory = Path(sys.argv[1])
    base = 0x10000000
    for i in range(4):
        for op in (*PHASE, 'ready'):
            name = 'leave' if op == 'exit' else op
            process_object(directory, f'kp_{name}{i}', base=base, slot=i, op=op)
    # Independently recreate the two negative controls from Emit.lean.
    finish = process_source(0, 'finish')
    checked_source(directory, 'broken_copy', finish.replace('T 19 21', 'L 21 0'), base=base)
    checked_source(directory, 'broken_publish', finish.replace('L 16 0', 'L 16 1'), base=base)
