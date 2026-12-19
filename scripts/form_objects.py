"""Build one Form leaf, never a reference object, in a private build directory."""
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def _checked(directory: Path, name: str, source: Path, kind: str, *args: str) -> str:
    if Path(name).name != name:
        raise ValueError(f'invalid output name: {name!r}')
    output = directory.absolute() / name
    reference = output.parent / 'reference' / name
    if output.exists() or output.is_symlink():
        raise FileExistsError(output)
    subprocess.run(['sha256sum', '--check', '--status', 'bootstrap/form.sha256'], cwd=ROOT, check=True)
    result = subprocess.run(['./form', *args, '--reference', reference, source.absolute(), output],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        tail = '\n'.join(result.stdout.splitlines()[-10:])
        raise RuntimeError(f'{name}: Form {kind} check failed\n{tail}')
    if output.read_bytes() != reference.read_bytes():
        raise ValueError(f'{name}: {kind} differs from reference')
    return result.stdout


def checked_object(directory: Path, symbol: str, source: Path, *, base: int | str = 0,
                   returns: str | None = None, name: str | None = None) -> str:
    """Require equality of the whole relocatable, including ABI and ELF metadata.

    The caller supplies a separately built reference and links only after success.
    In particular, a missing source, rejected option, or mismatch is not a reason
    to copy the reference. The compiler compares before publishing its output.
    """
    leaf = name or symbol
    if not leaf or Path(leaf).name != leaf:
        raise ValueError(f'invalid leaf name: {leaf!r}')
    args = ['--object', symbol, '--base', str(base)]
    if returns is not None:
        args.extend(['--return', returns])
    return _checked(directory, f'{leaf}.o', source, 'object', *args)


def with_image_claim(text: str, image: bytes) -> str:
    """Bind a plain fixture to independent little-endian ISA rows, without imports."""
    if not image or len(image) % 32:
        raise ValueError('expected nonempty four-word ISA rows')
    if any('@image' in line.partition('#')[0] for line in text.splitlines()):
        raise ValueError('fixture already quotes @image')

    def word(value: int) -> str:
        term = 'z'
        for bit in format(value, 'b') if value else '':
            term = f'({"o" if bit == "1" else "e"} {term})'
        return term

    rows = ['  (row ' + ' '.join(map(word, row)) for row in struct.iter_unpack('<4Q', image)]
    return text + """

def fixtureFold : Type4 := forall (W : Type2) (I : Type3),
  (W -> W) -> (W -> W) -> W -> (W -> W -> W -> W -> I -> I) -> I -> I
def fixtureExpected : fixtureFold := fun (W : Type2) (I : Type3) (e o : W -> W) (z : W)
  (row : W -> W -> W -> W -> I -> I) (nil : I) =>
""" + '\n'.join(rows) + ' nil' + ')' * len(rows) + """
theorem fixture_image (P : fixtureFold -> Prop) (h : P fixtureExpected) : P @image := h
"""


def checked_fixture(directory: Path, symbol: str, source: Path, *, base: int = 0) -> str:
    """Require the canonical ISA as well as the ELF for a standard fixture."""
    if not symbol.isascii() or not symbol.isidentifier():
        raise ValueError(f'invalid symbol: {symbol!r}')
    image = (directory / 'reference' / f'{symbol}.bin').read_bytes()
    text = with_image_claim(source.read_text(encoding='ascii'), image)
    with TemporaryDirectory(dir=directory) as tmp:
        linked = specialize(Path(tmp), symbol, text)
        _checked(directory, f'{symbol}.bin', linked, 'ISA', '--kind', 'form')
        return checked_object(directory, symbol, linked, base=base)


def specialize(directory: Path, symbol: str, text: str) -> Path:
    """Materialize a specialized Form template next to its checked object."""
    if not symbol.isascii() or not symbol.isidentifier():
        raise ValueError(f'invalid symbol: {symbol!r}')
    source = directory / f'{symbol}.form'
    with source.open('x', encoding='ascii') as stream:
        stream.write(text)
    return source


def checked_source(directory: Path, symbol: str, text: str, *, base: int = 0) -> str:
    return checked_fixture(directory, symbol, specialize(directory, symbol, text), base=base)


def checked_mutants(directory: Path, original: str, edits: dict[str, tuple[str, str]],
                    *, base: int) -> list[Path]:
    """Independently reproduce one-instruction faults from a checked fixture."""
    text = (directory / f'{original}.form').read_text(encoding='ascii')
    objects = []
    for symbol, (before, after) in edits.items():
        if text.count(before) != 1 or before == after:
            raise ValueError(f'{symbol}: expected one distinct mutation of {before}')
        checked_source(directory, symbol, text.replace(before, after), base=base)
        objects.append(directory / f'{symbol}.o')
    return objects
