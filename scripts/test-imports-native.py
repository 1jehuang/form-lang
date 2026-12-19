#!/usr/bin/env python3
"""Check the RV64 sibling resolver's exact frames against the source oracle."""
import importlib
import os
from pathlib import Path
import struct
import tempfile

import form_source

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]
LIMIT = 131072


def main(tmp):
    exe = native.kernel('imports', ROOT/'bootstrap/native.elf', tmp)

    def check(files, code, expected=b'', *, large=False):
        # widen supplies the extra NUL after the last source terminator.
        payload = native.widen(b''.join(name + b'\0' + text + b'\0' for name, text in files))
        _, status, frame = native.stage(exe, payload, native.SERIAL,
                                       native.MAX_CLOSURE+2 if large else 2*LIMIT+2,
                                       large=large, start=2700000 if large else native.TXT)
        actual = bytes(w for w, in struct.iter_unpack('<Q', frame))
        if status != code or actual != expected:
            pos = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b),
                       min(len(actual), len(expected)))
            raise AssertionError(f'{payload[::8][:64]!r}, byte {pos}: code {status}, '
                                 f'{actual[pos:pos+64]!r}, expected {code}, {expected[pos:pos+64]!r}')

    for stem in ('native', 'stage1', 'pipeline', 'registers-seed'):
        raw = (ROOT/f'bootstrap/{stem}.form').read_bytes()
        check([(stem.encode(), raw)], 0, b'\0' + raw + b'\0')
    raw = b' \tSIWALPMRTF0123456789\v\f\r\n\n  '
    check([(b'\xff.' + b'-'*253, raw)], 0, b'\0' + raw + b'\0')
    for raw in (
        (ROOT/'bootstrap/imports.form').read_bytes(), (ROOT/'examples/double.form').read_bytes(),
        (ROOT/'FormLang/BoundLedger.form').read_bytes(), b'\t \r\n\v', b'# only a comment',
        b' # heading\r\n  P 1 2 3  # code\r F\t\n\ndef x :\r\n  A\t\tB # desc\n  # ignored\n'
        b'\n  := y\n\tdef z :\vT\n  u\r\ttheorem t : P\n \tby term x\r \tmore\n end\n'
        b'\vnot_indented\f\n  other\nimported Z # not an import',
    ):
        check([(b'root-name', raw)], 0, b'\0' + b'\n'.join(form_source.declarations(raw)) + b'\0')

    for stem, dependencies in (('Claims', ('Equality',)), ('Refine', ('Core', 'Equality'))):
        path = ROOT/f'FormLang/{stem}.form'
        body = path.read_bytes()
        files = [(stem.encode(), body)]
        for child in dependencies:
            check(files, 1, child.encode() + b'\0')
            files.append((child.encode(), path.with_name(child + '.form').read_bytes()))
        local = b'\n'.join(line for line in form_source.declarations(body)
                           if line.split(None, 1)[0] != b'import')
        resolved = form_source.resolve(path, body)
        assert resolved.endswith(b'\n' + local)
        check(files, 0, resolved[:-len(local)-1] + b'\0' + local + b'\0')
    print('PASS: byte-exact bootstrap Sys, normalized declarations and real module closure')

    # DFS order is independent of snapshot order. Shared dependencies and
    # repeated requests occur once, including names that prefix one another.
    root = (b'R', b' # first\r\n import\tA_0 #\r import A\nimport A_0\n  root local')
    left = (b'A_0', b'import _\nimport B\n\tdef left\r\n   value')
    right = (b'A', b'import _\nimport B\n  right local')
    check([root], 1, b'A_0\0A\0')
    check([root, right, left], 1, b'_\0B\0')
    check([root, right, (b'B', b'  local B'), left, (b'_', b'def base')], 0,
          b'def base\nlocal B\ndef left value\nright local\0root local\0')
    check([(b'R', b'import A'), (b'A', b'# nothing')], 0, b'\0\0')
    check([(b'R', b'import A'), (b'A', b'def x')], 0, b'def x\0\0')
    for bad in (b'import', b'import # missing', b'import ../A', b'import A.form', b'import a b',
                b'import 1x', b'import a-', b'import \xff', b'import A\xff', b'F\rimport x',
                b'def a\n  import x', b'import A\nthing\nimport B'):
        check([(b'R', bad)], 2)
    check([(b'R', b'import A'), (b'A', b'import B\nimport ./C')], 2)
    check([(b'R', b'import R')], 3)
    check([(b'R', b'import A'), (b'A', b'import R')], 3)
    check([(b'R', b'import A'), (b'A', b'import B'), (b'B', b'import A')], 3)

    chain = [(b'N%d' % i, b'import N%d' % (i+1)) for i in range(64)]
    check(chain[:-1] + [(b'N63', b'def last')], 0, b'def last\0\0')
    check(chain + [(b'N64', b'def last')], 4)
    # An earlier missing module can change which dependency is seen first.
    shared = [(b'R', b'import Base\nimport N1')] + chain[1:] + [(b'N64', b'def last')]
    check(shared, 1, b'Base\0')
    check(shared + [(b'Base', b'import N64')], 0, b'def last\0\0')
    print('PASS: postorder, file boundaries, malformed imports, cycles and depth 64')

    names = [bytes((65+i//676, 65+i//26%26, 65+i%26)) for i in range(10000)]
    wide = (b'root', b''.join(b'import ' + name + b'\n' for name in names))
    check([wide], 1, b''.join(name + b'\0' for name in names))
    check([wide] + [(name, b'#') for name in reversed(names)], 0, b'\0\0')
    child = b'x' * (LIMIT - len(b'import A'))
    check([(b'R', b'import A'), (b'A', child)], 0, child + b'\0\0')
    for invalid in ([], [(b'', b'F')], [(b'R', b'')], [(b'R'*256, b'F')],
                    [(b'R', b'import A'), (b'A', b'')], [(b'R', b'F'), (b'R', b'F')],
                    [(b'R', b'F'), (b'1', b'x')], [(b'R', b'F'), (b'a-b', b'x')],
                    [(b'R', b'import A'), (b'A', child + b'x')], [(b'R', b'F'*(LIMIT+1))]):
        check(invalid, 5)
    # Stress the independent 393216-word snapshot bound with long stems.
    n, tail = divmod(393216 - 1, 258)
    full = [((b'N%d' % i).rjust(255, b'_'), b'#') for i in range(n)]
    check(full + [(b'R'*(tail-3), b'#')], 0, b'\0\0')
    check(full + [(b'R'*(tail-2), b'#')], 5)
    # The hosted aggregate limit counts every raw byte, even if the
    # module is not reached from the root. Fill the output as well.
    deps = [bytes([x]) for x in b'ABCDEFG']
    imports = b''.join(b'import ' + name + b'\n' for name in deps)
    body = b'r' * (LIMIT - len(imports))
    files = [(b'R', imports + body)] + [(name, name * LIMIT) for name in deps]
    check(files, 0, b'\n'.join(name * LIMIT for name in deps) + b'\0' + body + b'\0', large=True)
    check(files + [(b'Z', b'#')], 5, large=True)
    check([(b'R', b'R'*(LIMIT+1))], 5, large=True)
    print('PASS: 10000 sibling requests in one batch, raw and framed input bounds')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        main(Path(work).resolve())
