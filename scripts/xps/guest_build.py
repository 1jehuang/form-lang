"""Private copy of the complete Form production build for disposable XPS guests."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def run(d, *cmd, data=None, timeout=120):
    # Environment overrides cannot inject a shell, compiler flags, device
    # aliases or a user mtools configuration into a firmware test.
    proc = subprocess.run(cmd, cwd=d, env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin',
                          'HOME': str(d), 'TMPDIR': str(d)}, input=data or b'',
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    if proc.returncode:
        raise RuntimeError(f'{cmd[:3]} failed ({proc.returncode}): '
                           f'{proc.stdout[-1024:]!r} {proc.stderr[-1024:]!r}')
    return proc.stdout


def snapshot(d):
    root = d / 'guest'
    root.mkdir()
    # No copy of .lake, .git, arbitrary source trees, stale receipts, tool
    # output or local links. The builder authenticates its own inputs.
    # The publisher stamps compiler sources and the bootstrap image as
    # well as the executable. Never substitute an installed OS for this build.
    paths = [ROOT / p for p in ('form', 'bootstrap/form.sha256', 'bootstrap/host.txt',
                                'bootstrap/native.elf', 'scripts/kernel/fip/worker.py')]
    paths.extend((ROOT / 'bootstrap').glob('*.form'))
    paths.extend((ROOT / 'FormLang').glob('*.form'))
    for src in ('scripts/kernel', 'scripts/kprint'):
        paths.extend(p for p in (ROOT / src).rglob('*') if p.suffix in
                     {'.form', '.profile', '.awk', '.txt', '.ld', '.sha256', '.sh', '.inc'})
    for path in paths:
        if not path.is_file() or path.is_symlink():
            raise ValueError(f'unexpected build input {path}')
        target = root / path.relative_to(ROOT)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(path, target)
    return root


def kernel_build(d):
    root = snapshot(d)
    run(root, 'nice', '-n', '19', 'ionice', '-c3', 'bash', 'scripts/kernel/build.sh',
        'form-kernel', timeout=5400)
    return root / '.lake/serverless'
