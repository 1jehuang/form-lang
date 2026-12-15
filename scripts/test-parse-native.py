"""Compare the native parser's exact action bytes with a test-only oracle."""
import os
from pathlib import Path
import runpy
import tempfile

import form_source
from form_terms import Module


ROOT = Path(__file__).resolve().parents[1]
parse_terms = runpy.run_path(str(ROOT/'scripts/native-build.py'))['parse_terms']


def test(root):
    def parse(source):
        return parse_terms(source, ROOT/'bootstrap/native.elf', root, [])

    core = ROOT/'FormLang/Core.form'
    for lines in (
        list(form_source.declarations(form_source.resolve(core, core.read_bytes()))),
        [b'def Foo : Type := Prop', b'def bar : Foo := (fun (Foo : Foo) (b : Foo) => b) Foo'],
        [b'def level%d : Type30 := Type%d' % (i, i) for i in range(1, 31)],
        [b'def f : Type := ' + b'(' * 128 + b'Prop' + b')' * 128],
        [b'def f : Type := ' + b'fun (x : Type) ' + b'(x : x) '*127 + b'=> x'],
        [b'def f : Type := ' + b'Prop -> '*128 + b'Prop'],
        [b'def f : Type := ' + b'Prop '*128 + b'Prop'],
    ):
        oracle = Module()
        for line in lines:
            oracle.add(line)
        assert parse(b'\n'.join(lines)) == oracle.frame(), lines[0]

    for line in (b'def X : Type := X', b'theorem x : Prop by term later',
                 b'def Prop : Type := Prop', b'def x : Type01 := Prop',
                 b'def x : Type31 := Prop', b'def x : Type := Prop(Prop)',
                 b'def x : Type := fun (a : Type), a', b'def x : Type := Prop\ndef x : Type := Prop',
                 b'def x : Type := (fun (a : Type) => a) a', b'def x : Type := Prop @',
                 b'def x : Type := ' + b'Prop -> '*129 + b'Prop',
                 b'def x : Type := ' + b'Prop '*129 + b'Prop',
                 b'def x : Type := ' + b'(' * 129 + b'Prop' + b')' * 129):
        try:
            parse(line)
        except ValueError as error:
            assert 'in module' in str(error), error
        else:
            raise AssertionError(f'unexpectedly parsed {line[:70]!r}')
    print('PASS: native parser matches reference bytes and rejects malformed terms')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
