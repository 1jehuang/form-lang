"""Build both admission slots per tenant against DIR/reference/*.o."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from form_objects import checked_source

TENANTS = 65536


def tenant_id(text: str) -> int:
    # Like emit.lean, accept decimal naturals, not signs or digit separators.
    if not text.isascii() or not text.isdecimal():
        raise argparse.ArgumentTypeError('invalid tenant')
    digits = text.lstrip('0') or '0'
    if len(digits) > 5 or int(digits) >= TENANTS:
        raise argparse.ArgumentTypeError('tenant out of range')
    return int(digits)


def build_slot(directory: Path, template: str, tenant: int, slot: int) -> None:
    # After the four-word kernel records, each row holds a capacity and
    # two (phase, epoch, charge) triples. All offsets count words.
    owner = 64 + 4 * tenant
    capacity = 64 + 4 * TENANTS + 7 * tenant
    phase = capacity + 1 + 3 * slot
    peer = capacity + 1 + 3 * (1 - slot)
    for before, op in enumerate(('reserve', 'dispatch', 'finish')):
        symbol = f'kadmission_{tenant}_{slot}_{op}'
        # Both charge sites have r18 = zero and r1 = requested amount.
        source = template.format(
            owner=owner, capacity_word=capacity, peer_charge_word=peer + 2,
            phase_word=phase, epoch_word=phase + 1, charge_word=phase + 2,
            before=before, after=(before + 1) % 3, epoch_step=int(op == 'finish'),
            expected_charge_reg=18 if op == 'reserve' else 1,
            new_charge_reg=18 if op == 'finish' else 1)
        checked_source(directory, symbol, source, base='arg3')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, metavar='DIR')
    parser.add_argument('tenants', type=tenant_id, metavar='TENANT', nargs='+')
    args = parser.parse_args()
    template = (HERE / 'transition.form.in').read_text(encoding='ascii')
    for tenant in dict.fromkeys(args.tenants):
        for slot in (0, 1):
            build_slot(args.directory, template, tenant, slot)


if __name__ == '__main__':
    main()
