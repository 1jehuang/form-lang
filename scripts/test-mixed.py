"""Check proof erasure and publication through the real .form command."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKED = ['checked sum by affine', 'checked keep by logic', 'checked twice by logic',
           'checked first by term', 'checked first_keeps by term']


def test(work, host=ROOT/'form', root=ROOT):
    source, output = work/'sample.form', work/'image'
    sibling = work/'Library.form'
    sample = (root/'examples/mixed.form').read_text()
    # Compare the exact same named-register program. A bare P instruction
    # emits the same RV64 code but a different Sys tree in serialized mode.
    program, marker, _ = sample.partition('\ntheorem ')
    if not marker:
        raise AssertionError('missing mixed proof fixture')

    def run(text, *args, error=None):
        source.write_text(text)
        result = subprocess.run([host, source, *args], cwd=root, env={'PATH': ''},
                                capture_output=True, text=True, timeout=60)
        if error:
            if result.returncode != 1 or result.stderr.strip() != error:
                raise AssertionError(result)
        elif result.returncode:
            raise AssertionError(result)
        return result.stdout.splitlines()

    if run(sample, '--check', '--kind', 'rows') != CHECKED or output.exists():
        raise AssertionError('incorrect mixed proof-only result')
    # The extra imported declaration and the final witness share one term job.
    linked = 'import Library\n' + sample
    sibling.write_text('def Witness : Type := Prop\n')
    for kind in ('elf', 'rows', 'serialized'):
        args = output, '--kind', kind
        run(program, *args, '--unverified')
        plain = output.read_bytes()
        checked = run(linked, *args)
        expected = CHECKED[:3] + ['checked Witness by term'] + CHECKED[3:]
        if checked[:-1] != expected or not plain or output.read_bytes() != plain:
            raise AssertionError((kind, checked, 'proofs changed the code or were not checked'))

        output.write_bytes(b'previous successful build')
        prior = output.stat()
        for token, mutation, error in (
                ('in0 + in1', 'in0 + in0', 'theorem sum failed'),
                ('P -> P & P', 'P -> P & Q', 'theorem twice failed'),
                ('first A x y', 'first A y x', f'{source}:12: declaration first_keeps failed type checking')):
            run(linked.replace(token, mutation), *args, error=error)
            after = output.stat()
            if (not os.path.samestat(prior, after) or prior.st_mtime_ns != after.st_mtime_ns
                    or output.read_bytes() != b'previous successful build'):
                raise AssertionError((kind, error, 'prior output was changed'))

        output.unlink()
        sibling.write_text('def Witness : Type := Type\n')
        run(linked, *args, error=f'{sibling}:1: declaration Witness failed type checking')
        if set(work.iterdir()) != {source, sibling}:
            raise AssertionError((kind, 'published a rejected import or leaked a temporary file'))
        sibling.write_text('def Witness : Type := Prop\n')
    print('PASS: mixed proofs erased exactly, 12 rejected builds preserved prior or absent outputs')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
