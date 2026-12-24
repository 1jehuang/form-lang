"""Native declaration diagnostics. Run with an optional candidate executable."""
from pathlib import Path
import subprocess
import sys
import tempfile


FORM = (Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'form').resolve()
NAT = 'def Nat : Type := %type\ndef zero : Nat := %ctor\n'


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        directory = root / 'proof space'
        directory.mkdir()
        source = directory / 'Main.form'
        imported = directory / 'Library.form'
        output = root / 'output'
        output.write_bytes(b'preserve me')

        def run(*args):
            return subprocess.run([FORM, *args], cwd=root, env={'PATH': ''},
                                  capture_output=True, text=True, timeout=30)

        def reject(message, *args, token=None):
            files = [*directory.glob('*.form'), output]
            before = [f.read_bytes() for f in files]
            result = run(*(args or ('--check', source)))
            assert result.returncode == 1 and message in result.stderr, result
            if token:
                assert token in result.stderr, result
            assert [f.read_bytes() for f in files] == before
            return result.stderr

        source.write_text('import Library\ndef local : Nat := zero\n')
        imported.write_text(NAT)
        good = run('--check', source)
        assert good.returncode == 0 and not good.stderr, good
        assert good.stdout == ''.join(f'checked {name} by term\n' for name in ('Nat', 'zero', 'local')), good

        # The same root with changed dependency must not reuse old positions or verdicts.
        for eol in ('\n', '\r', '\r\n'):
            imported.write_bytes((NAT + '# comment\n\ndef broken : Nat :=\n  Missing\n').replace('\n', eol).encode())
            reject(f'{imported}:5: declaration broken unknown term name', token='Missing')

        imported.write_text(NAT)
        source.write_text('import Library\n' + '\n' * 100 + 'theorem bad : Nat := Nat\n')
        reject(f'{source}:102: declaration bad failed type checking')
        source.write_text('import Library\n# later occurrence\ndef zero : Nat := %ctor\n')
        reject(f'{source}:3: declaration zero duplicate theorem name')

        structure = 'structure Pair (s : Prop) : Prop where\n  first : s; second : s\n'
        source.write_text(structure.replace('first : s', 'first : Missing'))
        assert '.form:' not in reject('declaration Pair unknown term name')
        source.write_text(structure + 'def late : Type := Missing\n')
        reject(f'{source}:3: declaration late unknown term name', token='Missing')

        source.write_text('registers x\nx = 1\ndef broken : Type := Missing\n')
        for args in ((source, output), ('--proof-frame', source, output), ('--eval', source, 'broken')):
            reject(f'{source}:3: declaration broken unknown term name', *args, token='Missing')
        print('native declaration diagnostics passed')


if __name__ == '__main__':
    main()
