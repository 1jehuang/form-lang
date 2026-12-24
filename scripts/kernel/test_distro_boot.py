"""Boot stock dynamically linked tools from one private, uncompressed newc."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
ENV = {'PATH': '/usr/bin', 'LC_ALL': 'C'}
LOADER = '/lib64/ld-linux-x86-64.so.2'
ARGS = ['two words', '', 'a*b']
BANNER = b'Form Kernel: x86_64\n'
# No --stdin or --env bindings. Feed fd 0 from the image, pass the environment
# explicitly across exec. Native runs use a private prefix instead of guest /.
INIT = r'''#!/bin/sh
set -eu -o pipefail
export LC_ALL=C
printf 'init:%s:<%s>:%s\n' "$1" "$2" "$3"
r=${CONTROL_ROOT-}
cd "$r/empty"
shopt -s nullglob dotglob
files=(*)
[ "${#files[@]}" = 0 ]
[ -L "$r/relative" ] && [ -L "$r/absolute" ] || exit 91
if [ -z "$r" ]; then
    [ -L /lib64 ] && [ -x /lib64/ld-linux-x86-64.so.2 ] || exit 92
fi
/usr/bin/env -i LC_ALL=C TAG="$1" /bin/sh -ec '
    printf "tag=%s\n" "$TAG"
    exec /usr/bin/cat "$1" -
' child "$r/relative" < "$r/absolute" | /usr/bin/tr a-z A-Z | /usr/bin/sed '/^DROP:/d;s/^KEEP:/row:/' > "$r/tmp/result"
/usr/bin/cat "$r/tmp/result"
exit 37
'''


def base_tree(root, tools):
    for directory in ('usr', 'usr/bin', 'usr/lib', 'tmp'):
        (root / directory).mkdir()
    for name, target in {'bin': 'usr/bin', 'lib': 'usr/lib', 'lib64': 'usr/lib',
                         'usr/bin/sh': 'bash'}.items():
        (root / name).symlink_to(target)
    for tool in tools:
        copy_elf(root, Path('/usr/bin') / tool)


def stage(root):
    base_tree(root, ('bash', 'env', 'cat', 'tr', 'sed'))
    for directory in ('empty', 'data'):
        (root / directory).mkdir()
    (root / 'relative').symlink_to('data/header')
    (root / 'absolute').symlink_to('/data/input')
    (root / 'init').write_text(INIT)
    (root / 'init').chmod(0o755)
    (root / 'data/header').write_bytes(b'keep:start\n')
    (root / 'data/input').write_bytes(b'drop:noise\nkeep:a\0b\xff\nkeep:end\n')


# Only fixed public system tools, never an image-supplied executable.
def copy_elf(root, exe):
    source = public_source(exe)
    headers = subprocess.check_output(['readelf', '-Whl', source], env=ENV, text=True, timeout=10)
    if 'Advanced Micro Devices X86-64' not in headers or f'interpreter: {LOADER}]' not in headers:
        raise ValueError(f'unexpected ELF: {exe}')
    copy_public(exe, root / exe.relative_to('/'))
    deps = subprocess.check_output(['ldd', source], env=ENV, text=True, timeout=10)
    for line in deps.splitlines():
        if line.strip().startswith('linux-vdso.'):
            continue
        match = re.fullmatch(r'\s*(?:\S+ => )?(/\S+) \(0x[0-9a-f]+\)\s*', line)
        if not match:
            raise ValueError(line)
        lib = Path(match[1])
        # Preserve systemd's private RUNPATH and Neovim's absolute NEEDED entry.
        directory = root / 'usr/lib'
        if lib.parent == Path('/usr/lib/systemd') or lib == Path('/usr/lib/lua/5.1/lpeg.so'):
            directory = root / lib.parent.relative_to('/')
            directory.mkdir(parents=True, exist_ok=True)
        copy_public(lib, directory / lib.name)


def public_source(src):
    resolved = src.resolve(strict=True)
    st = resolved.stat()
    mode = st.st_mode
    allowed = {Path('/usr/bin'), Path('/usr/lib'), Path('/usr/lib/jstack/agent'),
               Path('/usr/lib/jstack/scripts'), Path('/usr/lib/jstack/waybar')}
    if resolved == Path('/usr/lib/lua/5.1/lpeg.so') or resolved.match('/usr/lib/systemd/libsystemd-shared-*.so'):
        allowed.add(resolved.parent)
    if (not resolved.is_file() or resolved.parent not in allowed
            or st.st_uid != 0 or not mode & 0o004 or mode & 0o6022):
        raise ValueError(src)
    return resolved


def copy_public(src, dst):
    resolved = public_source(src)
    shutil.copyfile(resolved, dst)
    dst.chmod(resolved.stat().st_mode & 0o777)


def archive(root, image, omit=None):
    names = [f'./{p.relative_to(root)}' for p in sorted(root.rglob('*')) if p != omit]
    with image.open('xb') as out:
        subprocess.run(['cpio', '-o', '-H', 'newc', '--null'], cwd=root, env=ENV,
                       input=('\0'.join(names) + '\0').encode(), stdout=out,
                       stderr=subprocess.PIPE, check=True)
    image.chmod(0o400)


def native(root, control):
    control.mkdir()
    for name in ('empty', 'tmp'):
        (control / name).mkdir()
    shutil.copytree(root / 'data', control / 'data')
    (control / 'relative').symlink_to('data/header')
    (control / 'absolute').symlink_to(control / 'data/input')
    return subprocess.run(['/usr/bin/bash', root / 'init', *ARGS], cwd=control,
                          env=dict(ENV, CONTROL_ROOT=str(control)), input=b'',
                          capture_output=True, timeout=10)


class DistroBoot(unittest.TestCase):
    def test_boot(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            root.mkdir()
            stage(root)
            ref = native(root, base / 'control')
            self.assertEqual((ref.returncode, ref.stdout, ref.stderr),
                             (37, b'init:two words:<>:a*b\nTAG=TWO WORDS\n'
                              b'row:START\nrow:A\0B\xff\nrow:END\n', b''))
            loader = root / 'usr/lib' / Path(LOADER).name
            self.assertTrue(loader.is_file())
            for missing in (False, True):
                image = base / ('missing.cpio' if missing else 'boot.cpio')
                archive(root, image, loader if missing else None)
                expected = (126, BANNER + b'Form Kernel: executable refused\n', b'') if missing else (
                    ref.returncode, BANNER + ref.stdout +
                    f'\nForm Kernel: exit {ref.returncode:#x} \n'.encode(), ref.stderr)
                for backend in ('--kvm', '--tcg'):
                    with self.subTest(backend=backend, missing_loader=missing):
                        result = subprocess.run([KERNEL, backend, '--report', '--memory', '512',
                                                 '--initramfs', image, '--', '/init', *ARGS],
                                                cwd=base, env=ENV, input=b'', capture_output=True,
                                                timeout=600)
                        self.assertEqual((result.returncode, result.stdout, result.stderr), expected)


if __name__ == '__main__':
    unittest.main()
