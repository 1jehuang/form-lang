"""Specialize the monitored Form fixtures in rv64boot's private build directory."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
from form_objects import with_image_claim


def form(*args):
    result = subprocess.run(['./form', *args], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        tail = '\n'.join(result.stdout.splitlines()[-10:])
        raise SystemExit(f'./form {" ".join(map(str, args))} failed\n{tail}')


def shared(name):
    # These modules put their Sys statement after imports and before proofs.
    # Check the full module (including its @image theorem) before inlining it.
    path = ROOT / 'FormLang' / f'{name}.form'
    form('--check', '--kind', 'rows', path)
    code, marker, _ = path.read_text(encoding='ascii').partition('\ndef ')
    if not marker:
        raise ValueError(f'missing declarations in {path}')
    return '\n'.join(line for line in code.splitlines() if not line.startswith('import '))


class Calls:
    """A format field such as {poke[100,1024]} supplies literal arguments."""
    def __init__(self, expand):
        self.expand = expand

    def __getitem__(self, key):
        return self.expand(*str(key).split(','))


def seq(*statements):
    return ''.join(f'S {stmt}\n' for stmt in statements[:-1]) + statements[-1]


def call(leaf, *inputs):
    # Set up the fixed-register ABI. None leaves a live input intact.
    loads = (f'L {r} {n}' for r, n in enumerate(inputs) if n is not None)
    return seq(*loads, leaf)


def programs():
    def source(name):
        return (HERE / name).read_text(encoding='ascii')

    store = source('poke.form.in')
    compare = source('expect.form.in')

    def poke(address, value):
        return store.format(address=address, value=value)

    def put(char):
        return poke(4096, ord(char))

    def read(reg, address):
        return f'S L 15 {address}\nR {reg} 15'

    def expect(reg, value):
        return compare.format(reg=reg, value=value, failure=put('!'))

    def word(address, value):
        return seq(read(11, address), expect(11, value))

    yield 'empty', source('empty.form')
    yield 'kernel', source('kernel.form.in').format(
        banner=seq(*map(put, 'Sys kernel on RV64: ')), poke=Calls(poke), newline=put('\n'))
    yield 'store-zero', source('store-zero.form')

    carve = shared('KernelCarve')
    ready = shared('KernelReady')
    pipe = source('pipe.form.in')
    send = pipe.format(check='M 5 1 16', available=5, cursor=2, transfer='T 22 2', update='P')
    receive = pipe.format(check='A 0', available=16, cursor=1, transfer='R 4 22', update='M')
    table = source('table.form.in')

    def pages(ownership, entry):
        leaf = table.format(ownership=ownership, entry=entry)
        return Calls(lambda index: call(leaf, 110, index, None, 1024, 1536, 4))

    yield 'form-kernel', source('form-kernel.form.in').format(
        poke=Calls(poke), read=Calls(read), expect=Calls(expect), word=Calls(word),
        put=Calls(put), newline=put('\n'), pick=call(ready, 3, 12),
        reserve=Calls(lambda n: call(carve, 100, 101, n, 102, 103)),
        map=pages(source('ownership.form'), 2), unmap=pages('A 0', 18),
        send=call(send, 120, 2), receive=call(receive, 120, 2))


def build(directory):
    subprocess.run(['sha256sum', '--check', '--status', 'bootstrap/form.sha256'],
                   cwd=ROOT, check=True)
    for name, text in programs():
        source = directory / f'{name}.form'
        reference = directory / 'reference'
        isa = reference / f'{name}.bin'
        flags = ()
        if name == 'empty':
            # The monitor calibration has no rows to quote or destination.
            # Still compare both outputs against the independent Lean files.
            if isa.read_bytes():
                raise ValueError('expected empty calibration ISA')
            flags = ('--unverified',)
        else:
            text = with_image_claim(text, isa.read_bytes())
        with source.open('x', encoding='ascii') as stream:
            stream.write(text)
        form(*flags, '--kind', 'rows', '--reference', isa, source, directory / f'{name}.bin')
        # No trial/fallback: only the reference backend has the r27 virtual
        # zero lowering. rv64boot decodes that one checked Form ISA image.
        if name != 'store-zero':
            form(*flags, '--kind', 'elf', '--reference', reference / f'{name}.elf', source, directory / f'{name}.elf')


if __name__ == '__main__':
    build(Path(sys.argv[1]).resolve(strict=True))
