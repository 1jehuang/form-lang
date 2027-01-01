"""Sibling snapshot for the joint architecture, not a contract generator."""
from hashlib import sha256
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
# The Display seal binds these exact inputs along with the browser sources.
# Never let an import choose an arbitrary path in the checkout or fall back
# to a checkout library when checking an already staged directory.
LIBRARIES = {
    ROOT / 'FormLang': (
        'BinNat', 'BinNatLeaf', 'CarrierGraph', 'CarrierWidth', 'Equality', 'MachineEvent',
        'NatArithLeaf', 'NatDivMod', 'NatIntLeaf', 'NatLin', 'Native', 'SystemBits', 'SystemPrefix',
        'SystemRam', 'SystemRamLaws', 'SystemWord', 'SystemWordLaws', 'TsoBase', 'TsoLogic', 'ULift',
        'WordDistances', 'WordRing', 'X64Isa', 'X64Word', 'X64WordLeaf'),
    ROOT / 'scripts/kernel': ('Words',),
    ROOT / 'scripts/kernel/access': ('AccessByteSpan', 'AccessLiteral', 'AccessOps', 'AccessRest',
                                    'AccessRound', 'AccessSize'),
}
LIBRARY_NAMES = frozenset(name for group in LIBRARIES.values() for name in group)


def inputs():
    paths = {path.stem: path for path in HERE.glob('*.form')}
    for library, names in LIBRARIES.items():
        for name in names:
            if name in paths:
                raise ValueError(f'ambiguous browser proof input: {name}')
            paths[name] = library / f'{name}.form'
    return paths


def snapshot(directory):
    directory.mkdir()
    for path in inputs().values():
        shutil.copyfile(path, directory / path.name)


def resolve(directory, root):
    """Match Form's import request batches, not a depth-first file traversal."""
    checkout = inputs() if directory.resolve() == HERE else None
    loaded, files, digest = {}, {}, sha256()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name in loaded:
            for dep in loaded[name]:
                visit(dep)
        else:
            path = checkout[name] if checkout is not None else directory / f'{name}.form'
            data = files[name] = path.read_bytes()
            digest.update(name.encode('ascii') + b'\0' + data + b'\0')
            loaded[name] = re.findall(r'(?m)^import (\w+)$', data.decode())

    while True:
        count, seen = len(loaded), set()
        visit(root)
        if len(loaded) == count:
            return digest.hexdigest(), files


def closure(directory, root, required=()):
    digest, files = resolve(directory, root)
    if not set(required) <= files.keys():
        raise ValueError('missing shared publication model')
    return digest.encode('ascii')
