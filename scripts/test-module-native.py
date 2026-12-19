"""Compare complete module jobs, not just verdicts, with the old host reader."""
import importlib
import os
from pathlib import Path
import struct
import tempfile

import form_source

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT/'bootstrap/native.elf'


def test(root):
    executable = native.kernel('module', COMPILER, root)

    def run(source, imported=b'', error=0):
        data = native.widen(imported + b'\0' + source)
        count, code, words = native.stage(executable, data, native.SERIAL, 1048576)
        assert code == error, (source[:100], error, code)
        if error:
            assert not words, source[:100]
            return
        # Do not mask the high bits of the words returned by the guest.
        result = bytes(w for w, in struct.iter_unpack('<Q', words))
        return count, result

    def compare(text):
        # The reference handles normalization and earlier theorem expansion.
        # The production guest receives the output of imports.form instead.
        program, claims = form_source.parse(text, proof_only_allowed=True)
        raw = not claims and program == text
        source = text if raw else b'\n'.join(form_source.declarations(text))
        tag = 2 if program.startswith(b'registers') else 1
        expected = bytearray([tag]) + program + b'\0'
        jobs = list(form_source.frames(claims))
        terms = [job for job in jobs if job[0] == 'term']
        by_name = {names[0].encode(): (rule, names, payload)
                   for rule, names, payload in jobs if rule != 'term'}
        ordered = [by_name[n] for n in claims if n in by_name] + terms
        for rule, names, payload in ordered:
            expected.append({'term': 3, 'logic': 4, 'affine': 5}[rule])
            expected += '\n'.join(names).encode() + b'\0' + payload + b'\0'
        count, result = run(source)
        assert len(claims) == count and result == expected, (source[:100], count)
        return count, result

    for file in (ROOT/'bootstrap/native.form', ROOT/'bootstrap/pipeline.form',
                 ROOT/'bootstrap/stage1.form', ROOT/'bootstrap/registers-seed.form',
                 ROOT/'bootstrap/registers.form', ROOT/'bootstrap/module.form',
                 ROOT/'examples/double.form', ROOT/'FormLang/Ledger.form',
                 ROOT/'FormLang/BoundLedger.form'):
        compare(file.read_bytes())
    for name in ('Claims', 'Refine'):
        file = ROOT/f'FormLang/{name}.form'
        compare(form_source.resolve(file, file.read_bytes()))

    # All three rules in one namespace, with a logical use of a theorem
    # that itself uses another theorem. Check exact original premises.
    terms = b'def U : Type := Prop\ntheorem id : forall (P : U), P -> P by term fun (P : U) (x : P) => x'
    affine = b'theorem abc0 : out2 = in0 + in1 by affine'
    logic = (b'theorem a : A -> A by logic intro; exact 1\n'
             b'theorem ab : A -> A by logic use a; exact 1\n'
             b'theorem abc : A -> A by logic use ab; use a; exact 2')
    program = b'registers a b c\nc = a + b'
    count, result = compare(b'\n'.join([program, terms, logic, affine]))
    assert run(b'\n'.join([program, logic, affine]), terms) == (count, result)
    compare(b'F\ntheorem 1_2:by -> by by logic intro; exact 1')
    compare(b'theorem\t_keep\t:\tP -> P\tby\tlogic\tintro; exact 1')
    print('PASS: exact program bytes, imports, proof names and expanded proof jobs')

    for bad in (b'F\ntherem fail : P by logic intro', b'F\ntheorem', b'F\ntheorem t : P',
                b'F\n' + terms + b'\nF', b'F\n' + logic + b'\nregisters a',
                b'theorem t : P by logicx intro', b'theorem t : P by logic',
                b'F\ntheorem a-b : P by logic intro', b'def : Type := Prop'):
        run(bad, error=1)
    for bad in (b'F', affine, program, logic, terms + b'\n' + affine):
        run(b'F', bad, 2)
    run(b'def abc0 : Type := Prop\n' + affine, error=3)
    run(b'F\ntheorem id : P by logic intro', terms, 3)
    for imported in (b'a', b'z', b'abc0', b'id', b'ab', b'a b'):
        use = b'theorem a : P by logic use ' + imported + b'; exact 1'
        run(affine + b'\n' + use + b'\n' + logic, terms, 4)
    print('PASS: rejected malformed declarations, executable imports, aliases and invalid uses')

    compare(b'F' + b' '*(131072-1))
    run(b'F' + b' '*131072, error=5)
    run(b'F\x01', error=5)
    # A short source with enough reuse to blow the single-job or aggregate
    # limit must never publish a partial list of required proof obligations.
    huge = b'theorem t : ' + b'A'*65000 + b' by logic intro\n'
    run(huge + b'theorem u : B by logic use t; use t; use t; intro', error=5)
    run(huge + b'\n'.join(b'theorem u%d : B by logic use t; intro' % i for i in range(17)), error=7)
    print('PASS: exact Sys span, oversized sources and bounded theorem expansion')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        test(Path(work).resolve())
