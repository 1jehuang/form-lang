"""Exercise the profile reader and multi-module work seal without publishing."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIMIT = 192 * 1024


def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, root / source.name)
        profile = root / 'EfiProfile.form'
        original = profile.read_bytes()
        # Interior whitespace in an existing law leaves its type unchanged.
        split = original.rindex(b' 0x8a11000')
        full = original[:split] + b' ' * (LIMIT - len(original)) + original[split:]
        if len(full) != LIMIT or full.index(b'module DiskBoot ') <= 140000:
            raise AssertionError('fixture no longer crosses old shadow')

        def check(label, data, accept=False, pin=None):
            profile.write_bytes(data)
            args = [HERE.parents[1] / 'form', '--cost']
            if pin:
                args.extend(['--architecture', '2:' + pin])
            result = subprocess.run([*args, 'DiskBoot.form'], cwd=root,
                                    capture_output=True)
            report = result.stdout + result.stderr
            if (result.returncode < 0 or (result.returncode == 0) != accept
                    or (accept and b'dtProbe' not in report)):
                raise AssertionError((label, result.returncode, report[-400:]))
            print(label, len(data), result.returncode, report[:100], flush=True)

        check('maximum', full, True)
        check('overflow', full[:split] + b' ' + full[split:])
        digest = hashlib.sha256(full).hexdigest()
        check('pinned', full, True, digest)
        check('stale pin', full.replace(b'dtBind 2 r----/r----',
                                       b'dtBind 2 r----/rw---'), pin=digest)
        check('direct read denied', full.replace(b'dtBind 2 r----/r----',
                                                 b'dtBind 2 -----/r----'))
        check('transitive effects denied', full.replace(b'dtProbe 4 r----/rwadm',
                                                        b'dtProbe 4 r----/r----'))


if __name__ == '__main__':
    main()
