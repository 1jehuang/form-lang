"""Build both admission slots per tenant against DIR/reference/*.bin and *.o."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from form_objects import checked_object, specialize, with_image_claim

TENANTS = 65536


def tenant_id(text: str) -> int:
    # Restrict input to ASCII digits before normalizing symbol names.
    if not text.isascii() or not text.isdecimal():
        raise argparse.ArgumentTypeError('invalid tenant')
    digits = text.lstrip('0') or '0'
    if len(digits) > 5 or int(digits) >= TENANTS:
        raise argparse.ArgumentTypeError('tenant out of range')
    return int(digits)


def build_slot(directory: Path, template: str, tenant: int, slot: int) -> dict[str, Path]:
    if tenant not in range(TENANTS) or slot not in (0, 1):
        raise ValueError('invalid tenant or slot')
    sources = {}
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
        image = (directory / "reference" / f"{symbol}.bin").read_bytes()
        source = with_image_claim(source, image)
        sources[symbol] = specialize(directory, symbol, source)
        checked_object(directory, symbol, sources[symbol], base='arg3', returns='16')
    return sources


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, metavar='DIR')
    parser.add_argument('tenants', type=tenant_id, metavar='TENANT', nargs='+')
    args = parser.parse_args()
    template = (HERE / 'transition.form.in').read_text(encoding='ascii')
    sources = {}
    for tenant in dict.fromkeys(args.tenants):
        for slot in (0, 1):
            sources.update(build_slot(args.directory, template, tenant, slot))
    # The legacy Lean leaf contract (kernel_artifacts, `account.Checked`) is
    # covered in Form: each fixture_image binds the emitted image to
    # reference/*.bin = kaImgB, kaEmit_sound equates kaImgB with
    # kaAsm (compile (transition t b op)), and KAdmissionSafe proves
    # machine_safe and transition_spec's companions for that transition.


if __name__ == '__main__':
    main()
