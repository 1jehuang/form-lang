"""Check both text adapters against the Lean prefix oracle and malformed controls."""
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from form_prefix import check_prefix

ROOT = Path(__file__).resolve().parents[1]
BAD = ['0 5 0 0 0', 'L 3', 'S F', 'I F F', 'W 1', 'T L 2 4', 'A 1 99 0 0 0',
       'A 1 5 0 0 1', 'A 1 7 1 0 0', 'A 1 0 1 0', '   ', 'S F S F']


def accepted(text):
    try:
        check_prefix(text)
    except ValueError:
        return False
    return True


def differential():
    cases = BAD + ['F F', 'F0', 'S I 1 W 0 F A 0 F', 'S!W1L0/2P3_4/5',
                   'A 2 7 1 1 0 8 0 1 2', 'L 1 18446744073709551615']
    for length in range(1, 5):
        cases.extend(' '.join(ts) for ts in product('SIWALPMRTF0', repeat=length))
    cases.extend(f'A 1 {op} {a} {b} {c}' for op, a, b, c in
                 product(range(11), range(3), range(3), range(4)))
    result = subprocess.run(['lake', 'env', 'lean', '--run', 'scripts/PrefixProbe.lean'],
                            cwd=ROOT, input='\n'.join(cases)+'\n', text=True,
                            stdout=subprocess.PIPE, check=True)
    for text, answer in zip(cases, result.stdout.splitlines(), strict=True):
        if answer not in ('yes', 'no') or accepted(text.encode()) != (answer == 'yes'):
            raise ValueError(f'prefix disagreement on {text!r}: {answer!r}')
    if not accepted(b'W0 ' * 30000 + b'F') or not accepted(b'A ' + b'0' * 5000):
        raise ValueError('valid deep or zero-padded input rejected')
    print(f'PASS: {len(cases)} prefix decisions agree with Lean, including raw encoding controls')


def reject(compiler):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        source, output = Path(tmp)/'input', Path(tmp)/'output'
        for text in BAD + ['L 0 18446744073709551616', 'A 18446744073709551615']:
            source.write_text(text, encoding='ascii')
            for cmd in (['scripts/compile-image.sh', source, output],
                        ['scripts/compile-image.sh', source, output, ROOT/'bootstrap/native.elf'],
                        [sys.executable, 'scripts/bootstrap-rebuild.py', '--text', compiler, source, output]):
                output.write_bytes(b'prior')
                r = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=10)
                reason = (b'invalid compiler output cursor' if cmd[0] == 'scripts/compile-image.sh'
                          else b'invalid compiler prefix')
                if (not r.returncode or reason not in r.stderr or
                        output.read_bytes() != b'prior'):
                    raise ValueError(f'{cmd}: did not reject {text!r} without publication: {r.stderr}')
    print('PASS: malformed-prefix controls preserved prior output in Form, QEMU and reference adapters')


def default_compiler(tmp):
    """Build compiler.bin from bootstrap/pipeline.form with the pinned
    native.elf, as reference-bootstrap.sh does, and require its pin."""
    out = Path(tmp)/'compiler3.bin'
    subprocess.run([sys.executable, 'scripts/native-build.py', '--unverified', '--kind', 'form',
                    'bootstrap/pipeline.form', out, ROOT/'bootstrap/native.elf'],
                   cwd=ROOT, check=True, capture_output=True, timeout=600)
    from hashlib import sha256
    if sha256(out.read_bytes()).hexdigest() != (ROOT/'bootstrap/compiler.sha256').read_text().split()[0]:
        raise ValueError('rebuilt compiler does not match bootstrap/compiler.sha256')
    return out


if __name__ == '__main__':
    differential()
    if len(sys.argv) > 1:
        reject(Path(sys.argv[1]).resolve())
    else:
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
            reject(default_compiler(tmp))
