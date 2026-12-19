#!/usr/bin/env python3
"""Native verified-default admission and output preservation regressions."""

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
OPT = '--unverified'
PRIOR = b'keep this output'


def exercise(compiler, work):
    source = work / 'A.form'
    output = work / 'artifact'
    failures = []
    count = 0

    def run(label, args, expected, writes=False):
        nonlocal count
        count += 1
        output.write_bytes(PRIOR)
        result = subprocess.run([compiler, *args], cwd=work, capture_output=True, timeout=30)
        data = output.read_bytes() if output.is_file() else None
        good_output = data not in (None, b'', PRIOR) if writes and expected == 'ok' else data == PRIOR
        good_status = result.returncode == 0 if expected == 'ok' else result.returncode > 0
        if not good_output or not good_status or (expected == 'missing' and OPT.encode() not in result.stderr):
            failures.append(f'{label}: {args} expected {expected}, got {result.returncode}, '
                            f'output correct={good_output}, stderr={result.stderr[-300:]!r}')

    def case(label, text, mode=(), expected='missing', opt='ok'):
        source.write_text(text)
        writes = '--check' not in mode
        paths = ['A.form', 'artifact'] if writes else ['A.form']
        run(label, [*mode, *paths], expected, writes)
        run(label, [*mode, OPT, *paths], opt, writes)

    raw = 'P 2 0 1\n'
    registers = 'registers x y result\nresult = x + y\n'
    proof = 'theorem sum : out2 = in0 + in1 by affine\n'
    logic = 'theorem keep : P -> P by logic intro; exact 1\n'
    definition = 'def ident (P : Prop) (h : P) : P := h\n'
    check = ('--check',)
    case('library', definition + logic, check, 'ok')
    for name in ('double', 'mixed', 'image'):
        text = (EXAMPLES / f'{name}.form').read_text()
        case(name, text, expected='ok')
        case(name, text, check, 'ok')
    case('simd', (EXAMPLES / 'simd.form').read_text())
    for program in (raw, registers):
        for mode in ((), ('--kind', 'elf'), ('--kind', 'form'), ('--kind', 'serialized'),
                     ('--object', 'leaf')):
            case(program.split()[0], program, mode)
        case('no declarations', program, check, 'reject', 'reject')
        case('linked', program + proof, expected='ok')
        case('linked', program + proof, check, 'ok')
        for mode in ((), check):
            case('false affine', program + proof.replace('in1', 'in0'), mode, 'reject', 'reject')
            case('bad logic after proof', program + proof + logic.replace('P -> P', 'P -> Q'),
                 mode, 'reject', 'reject')
            case('definition only', program + definition, mode)
            case('logic only', program + logic, mode)
            case("unwritten register", program + "theorem keep : out0 = in0 by affine\n", mode)

    image = (EXAMPLES / 'image.form').read_text()
    quote, marker, _ = image.partition('theorem sum :')
    if not marker or '@image' not in quote:
        raise AssertionError('image fixture changed')
    for mode in ((), check, ('--proof-frame',)):
        case('image without affine', quote, mode)

    plain = 'system\nproc leaf x\nreturn x\nend\n'
    assembly = ('--assembly',)
    case('plain', plain, assembly)
    case('plain without declaration', plain, check, 'reject', 'reject')
    for mode in (assembly, check, ('--proof-frame',)):
        case('plain unrelated', plain + definition, mode)

    system = plain.replace('system', 'system implements Model')
    closure = sha256(b'A\0' + system.encode() + b'\0').hexdigest()
    profile = f'architecture 1\nmodule A {closure}\nproc leaf 1 -----\n'.encode()
    (work / 'Model.form').write_bytes(profile)
    digest = sha256(profile).hexdigest()
    for mode in (assembly, check, ('--proof-frame',)):
        case('v1', system, mode)
        case('pinned v1', system, (*mode, '--architecture', digest))
        for pin in ('0' * 64, '2:' + digest):
            run('wrong pin or version', [*mode, '--architecture', pin, OPT, 'A.form',
                                         *([] if mode == check else ['artifact'])], 'reject')

    source.write_text(raw)
    run('duplicate', [OPT, OPT, 'A.form', 'artifact'], 'reject')
    run('default restored', ['A.form', 'artifact'], 'missing')
    for command in (['--help'], ['--audit'], ['--rebuild', 'artifact'],
                    ['--port', 'A.form', 'artifact'], ['--bare-request', 'A.form', 'artifact'],
                    ['--build', 'A.form', 'artifact', '--profile', 'form-isa/test',
                     '--certificate', 'A.form']):
        run('unsupported', [command[0], OPT, *command[1:]], 'reject')
        run('unsupported prefix', [OPT, *command], 'reject')
    if failures:
        raise AssertionError(f'{len(failures)}/{count} failed:\n' + '\n'.join(failures))
    print(f'{count} native admission checks passed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', nargs='?', type=Path, default=Path('./form'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        exercise(args.compiler.resolve(strict=True), Path(directory))
