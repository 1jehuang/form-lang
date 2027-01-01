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
        diagnostic = {'missing': OPT.encode(), 'whole': b'missing implementation proof for whole program'}.get(expected, b'')
        if not good_output or not good_status or diagnostic not in result.stderr:
            failures.append(f'{label}: {args} expected {expected}, got {result.returncode}, '
                            f'output correct={good_output}, stderr={result.stderr[-300:]!r}')

    elf = ('--kind', 'elf')
    rows = ('--kind', 'rows')
    form = ('--kind', 'form')
    check = ('--check',)
    component = (*check, *rows)

    def case(label, text, mode=elf, expected='missing', opt='ok'):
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
    case('library', definition + logic, check, 'ok')
    # A transport, an affine result, or both used to authorize these
    # programs. Neither checking nor producing an image permits a downgrade.
    for name in ('double', 'mixed', 'image'):
        text = (EXAMPLES / f'{name}.form').read_text()
        case(name, text, expected='ok')
        case(name, text, component, 'ok')
        case(name, text, rows, 'ok')
        for mode in ((), form, check):
            case(name, text, mode, 'whole', 'whole')
    case('simd', (EXAMPLES / 'simd.form').read_text())
    for program in (raw, registers):
        for mode in (elf, rows, ('--kind', 'serialized'), ('--object', 'leaf')):
            case(program.split()[0], program, mode)
        case('no declarations', program, check, 'reject', 'reject')
        case('linked', program + proof, expected='ok')
        case('linked', program + proof, component, 'ok')
        redundant = ('S ' if program == raw else '') + program + program.splitlines()[-1] + '\n' + proof
        case('still affine', redundant, component, 'ok')
        for mode in ((), form, check):
            case('linked only', program + proof, mode, 'whole', 'whole')
            case('redundant', redundant, mode, 'whole', 'whole')
        for mode in (elf, component):
            case('false affine', program + proof.replace('in1', 'in0'), mode, 'reject', 'reject')
            case('bad logic after proof', program + proof + logic.replace('P -> P', 'P -> Q'),
                 mode, 'reject', 'reject')
            case('definition only', program + definition, mode)
            case('logic only', program + logic, mode)
            case("unwritten register", program + "theorem keep : out0 = in0 by affine\n", mode)

    # A matching external artifact is not a proof about the source. These
    # programs emit the same bytes because affine declarations are erased.
    for mode in (elf, rows, ('--kind', 'serialized'), ('--object', 'leaf')):
        source.write_text(registers + proof)
        run('reference from linked build', [*mode, 'A.form', 'artifact'], 'ok', True)
        (work / 'good').write_bytes(output.read_bytes())
        if mode == rows:
            for target in ((), form):
                case('reference does not promote a component', registers + proof,
                     (*target, '--reference', 'good'), 'whole', 'whole')
        case('same bytes, stripped proof', registers, (*mode, '--reference', 'good'))
        case('same bytes, false proof', registers + proof.replace('in1', 'in0'),
             (*mode, '--reference', 'good'), 'reject', 'reject')

    # Even a valid proof involving other snapshots cannot stand in for
    # transport from an earlier model to this build's Form instructions.
    for atom in ('@source', '@payload'):
        claim = ('def Bytes : Type4 := forall (B : Type2) (L : Type3), '
                 '(B -> B) -> (B -> B) -> B -> (B -> L -> L) -> L -> L\n'
                 f'def snapshot : Bytes := {atom}\n'
                 f'theorem kept (P : Bytes -> Prop) (h : P snapshot) : P {atom} := h\n')
        for mode in (elf, component, ('--proof-frame',)):
            case(f'only {atom}', registers + claim, mode)

    image = (EXAMPLES / 'image.form').read_text()
    quote, marker, _ = image.partition('theorem sum :')
    if not marker or '@image' not in quote:
        raise AssertionError('image fixture changed')
    for mode in ((), form, check):
        case('transport only', quote, mode, 'whole', 'whole')
    for mode in (elf, component, ('--proof-frame',)):
        # Unlike a bare reference, this target relates a pre-existing model
        # to the entire image. The proof's spelling and name are irrelevant.
        case('whole image', quote.replace('exact_row', 'renamed'), mode, 'ok')
        case('changed instruction', quote.replace('x + y', 'y + x'), mode, 'reject', 'reject')
        prefix = quote.split('theorem exact_row', 1)[0]
        case('quotation only', prefix + 'def seen : ImageFold := @image\n', mode)
        case('quote in premise', quote.replace('P expected', 'P @image'), mode)
        case('model aliases image', prefix + 'def mirror : ImageFold := @image\n' +
             'theorem t (P : ImageFold -> Prop) (h : P mirror) : P @image := h\n', mode)
        case('dropped quote', prefix +
             'theorem t (P : ImageFold -> Prop) (h : P expected) : '
             'P ((fun (x : ImageFold) => expected) @image) := h\n', mode)
        case('unrelated later proof', prefix +
             'def seen : ImageFold := @image\ntheorem exact_row (P : Prop) (x : P) : P := x\n', mode)

    pair = 'S P 2 0 1 L 3 7\n' + proof
    case('unproved final register', pair)
    case('selected result', pair, ('--object', 'leaf', '--return', '2'), 'ok')
    case('unproved second return', pair, ('--object', 'leaf', '--return', '2,3'))
    case('both results', pair + 'theorem seven : out3 = 7 by affine\n',
         ('--object', 'leaf', '--return', '2,3'), 'ok')
    case('only preserved return', pair + 'theorem same : out0 = in0 by affine\n',
         ('--object', 'leaf', '--return', '0'))
    (work / 'Imported.form').write_text(definition)
    case('imports only', 'import Imported\n' + registers)
    (work / 'raw.sys').write_text(raw)
    run('raw suffix', ['raw.sys', 'artifact'], 'missing')
    run('raw program cannot opt out', [OPT, 'raw.sys', 'artifact'], 'whole')
    run('explicit raw', [*elf, OPT, 'raw.sys', 'artifact'], 'ok', True)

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
                    ['--build', 'A.form', 'artifact', '--spec', 'form-isa/test',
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
