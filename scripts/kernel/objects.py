"""Shared resident and paired kernel leaves. Run from a built checkout."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import ROOT, checked_object
from kernel_artifacts import check_artifacts
from reset_ref import elf_obj, reset_object
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kinvoke'))
import invoke_ref  # noqa: E402
import re  # noqa: E402

DISPATCH = ROOT / 'FormLang' / 'X64DispatchExpected.form'


def literal_bytes(path, name):
    m = re.search(rf'^def {name} : Bytes := (.*)$', path.read_text(encoding='ascii'), re.M)
    if not m:
        raise ValueError(f'missing def {name}')
    return invoke_ref.literal(m.group(1))

# Expected claim and its independent row expression, memory base, return registers.
LEAVES = {
    'Carve': ('carve_image', 'carveRows', 0, None),
    'Reset': ('reset_image', 'resetRows', 0, None),
    'Dispatch': ('dispatch_image', 'dispatchRows', 0, None),
    'Invoke': ('kernel_invoke_rows', 'kiExpected', 0, '4,5'),
    'Ready': ('kernel_ready_image', 'krSchedule', 6291456, '20'),
}


def literal_vals(stem, name, prefix):
    """Byte values of an NList literal of zero/one numerals built with PREFIXB0/B1."""
    text = (ROOT / 'FormLang' / f'X64{stem}Expected.form').read_text(encoding='ascii')
    m = re.search(rf'^def {name} : NList := (.*)$', text, re.M)
    if not m or not m.group(1).rstrip(')').endswith('nil'):
        raise ValueError(f'missing def {name}')
    out = []
    for item in m.group(1).split('(cons ')[1:]:
        toks = re.findall(rf'{prefix}B[01]|one|zero', item)
        if toks and toks[0] == 'zero':
            out.append(0)
            continue
        n = 1
        for t in reversed(toks[:-1]):
            n = 2 * n + (t[-1] == '1')
        out.append(n)
    if any(v > 255 for v in out):
        raise ValueError(f'{name}: not byte values')
    return bytes(out)


def references(directory, leaves):
    """Keep every Lean-produced object out of the link directory."""
    ref = directory / 'reference'
    ref.mkdir()
    if 'Reset' in leaves:
        # Form-proved resetBytes (X64ResetBytes.form: reset_encodeAll) in an elfObj wrapper.
        (ref / 'reset.o').write_bytes(reset_object())
    if 'Invoke' in leaves:
        # Form-proved invokeBytes (X64InvokeBytes.form: invoke_bytes = encodeAll ivProg).
        (ref / 'invoke.o').write_bytes(elf_obj('form_invoke', invoke_ref.read()[0]))
    if 'Dispatch' in leaves:
        # Ported pin dispatchBytes (X64DispatchExpected.form). OPEN: its encodeAll
        # link (Lean `encoded`) is not yet proved in Form.
        (ref / 'dispatch.o').write_bytes(elf_obj('form_dispatch', literal_bytes(DISPATCH, 'dispatchBytes')))
    # Form-proved byte values (X64CarveBytes carve_encodeAll, X64ReadyBytes
    # ready_encodeAll: encoder image of the lowered program).
    for stem, theorem in (('Carve', 'carve_encodeAll'), ('Ready', 'ready_encodeAll')):
        if stem in leaves:
            log = subprocess.run(['./form', '--check', f'FormLang/X64{stem}Bytes.form'], cwd=ROOT,
                                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
            if f'checked {theorem} by term' not in log.splitlines():
                raise ValueError(f'{stem}: byte proof {theorem} failed\n{log[-1000:]}')
    if 'Carve' in leaves:
        (ref / 'carve.o').write_bytes(elf_obj('form_carve', literal_vals('Carve', 'carveVals', 'kcx')))
    if 'Ready' in leaves:
        (ref / 'ready.o').write_bytes(elf_obj('form_ready', literal_vals('Ready', 'readyVals', 'krx')))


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
