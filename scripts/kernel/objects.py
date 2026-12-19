"""Shared resident and paired kernel leaves. Run from a built checkout."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import ROOT, checked_object
from kernel_artifacts import check_artifacts

# Expected claim and its independent row expression, memory base, return registers.
LEAVES = {
    'Carve': ('carve_image', 'carveRows', 0, None),
    'Reset': ('reset_image', 'resetRows', 0, None),
    'Dispatch': ('dispatch_image', 'dispatchRows', 0, None),
    'Invoke': ('kernel_invoke_rows', 'kiExpected', 0, '4,5'),
    'Ready': ('kernel_ready_image', 'krSchedule', 6291456, '20'),
}


def references(directory, leaves):
    """Keep every Lean-produced object out of the link directory."""
    ref = directory / 'reference'
    ref.mkdir()
    lean = ['lake', 'env', 'lean', '--run']
    if {'Reset', 'Invoke'}.intersection(leaves):
        subprocess.run([*lean, 'scripts/serverless/emit.lean', ref], cwd=ROOT, check=True)
    if 'Dispatch' in leaves:
        subprocess.run([*lean, 'scripts/formboot/Dispatch.lean', ref / 'dispatch.o'], cwd=ROOT, check=True)
    if 'Carve' in leaves:
        subprocess.run([*lean, 'scripts/formrace/emit.lean', ref / 'carve.o'], cwd=ROOT, check=True)
    if 'Ready' in leaves:
        subprocess.run([*lean, 'scripts/kernel/Ready.lean', ref / 'ready.o'], cwd=ROOT, check=True)


def build_leaf(directory, stem, source):
    claim, rows, base, returns = LEAVES[stem]
    # Proofs are erased. Equal objects cannot detect a missing claim, or a
    # same-named tautology. Require the reviewed declaration AND its check.
    theorem = f'theorem {claim} (P : Words -> Prop) (h : P {rows}) : P (imageWords @image) := h'
    name = stem.lower()
    raw_claim = f'{name}_raw_image'
    raw = f'theorem {raw_claim} (P : ImageFold -> Prop) (h : P {name}Raw) : P @image := h'
    text = source.read_text()
    lines = text.splitlines()
    if lines.count(raw) != 1 or lines.count(theorem) != 1 or lines.index(raw) >= lines.index(theorem):
        raise ValueError(f'{stem}: missing or changed row claims {raw_claim}, {claim}')
    claims = [raw_claim, claim]
    if stem == 'Reset':
        contract = 'theorem reset_contract : ResetContract (imageWords @image) := resetVerified'
        if lines.count('import ResetProof') != 1 or lines.count(contract) != 1 or lines[-1] != contract:
            raise ValueError('Reset: require the reviewed reset_contract after both row claims')
        claims.append('reset_contract')
    if text.count('@') != len(claims):
        raise ValueError(f'{stem}: unexpected image use outside row claims and contracts')
    log = checked_object(directory, f'form_{name}', source, name=name, base=base, returns=returns)
    checked = log.splitlines()
    for required in claims:
        if checked.count(f'checked {required} by term') != 1:
            raise ValueError(f'{stem}: expected one checked claim {required}')
    print(f'PASS: {stem} Form object and {", ".join(claims)}')


def build_leaves(directory, leaves):
    references(directory.absolute(), leaves)
    sources = {}
    for stem in leaves:
        source = ROOT / 'FormLang' / f'Kernel{stem}.form'
        build_leaf(directory, stem, source)
        sources[stem.lower()] = source
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('leaves', nargs='+', choices=LEAVES)
    args = parser.parse_args()
    check_artifacts(args.directory, build_leaves(args.directory, args.leaves))


if __name__ == '__main__':
    main()
