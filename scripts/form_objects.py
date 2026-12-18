"""Build one Form leaf, never a reference object, in a private build directory."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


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
    output = directory.absolute() / f'{leaf}.o'
    reference = output.parent / 'reference' / output.name
    if output.exists() or output.is_symlink():
        raise FileExistsError(output)
    subprocess.run(['sha256sum', '--check', '--status', 'bootstrap/form.sha256'], cwd=ROOT, check=True)
    args = ['./form', '--object', symbol, '--base', str(base)]
    if returns is not None:
        args.extend(['--return', returns])
    result = subprocess.run([*args, '--reference', reference, source.absolute(), output],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(f'{symbol}: Form object check failed\n' + '\n'.join(result.stdout.splitlines()[-10:]))
    if output.read_bytes() != reference.read_bytes():
        raise ValueError(f'{symbol}: object differs from reference')
    return result.stdout


def checked_source(directory: Path, symbol: str, text: str, *, base: int | str = 0,
                   returns: str | None = None) -> str:
    """Materialize a specialized Form template next to its checked object."""
    if not symbol.isascii() or not symbol.isidentifier():
        raise ValueError(f'invalid symbol: {symbol!r}')
    source = directory / f'{symbol}.form'
    with source.open('x', encoding='ascii') as stream:
        stream.write(text)
    return checked_object(directory, symbol, source, base=base, returns=returns)
