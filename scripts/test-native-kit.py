#!/usr/bin/env python3
"""External interoperability checks for the Form-only distribution and cold input.

The one Git adapter selects a commit. All calls to the extracted executable
use an empty environment, and the tests never extract unverified paths.
"""
from hashlib import sha256
import io
import os
from pathlib import Path
import re
import shutil
import stat
import struct
import subprocess
import tarfile
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'form-linux-x86_64/'


def run(kit, *args, error=None, executable='./form'):
    result = subprocess.run([executable, *args], cwd=kit, env={}, capture_output=True,
                            text=True, timeout=1200)
    if (result.returncode != (0 if error is None else 1) or
            (error is not None and error not in result.stderr)):
        raise AssertionError((args, result.returncode, result.stdout[-500:], result.stderr))


def git(*args):
    return subprocess.check_output(['git', '--no-replace-objects', *args], cwd=ROOT)


def snapshot(commit):
    def read(path):
        return git('cat-file', 'blob', f'{commit}:{path}')

    # Independent admission list, not every tracked file under bootstrap/.
    host = read('bootstrap/host.txt')
    modules = {line.split(' ', 1)[1] for line in host.decode('ascii').splitlines()
               if 407 <= int(line[:3]) <= 463}
    if not all(re.fullmatch(r'bootstrap/[a-z_0-9]+\.form', name) for name in modules):
        raise AssertionError('unexpected host module name')
    cold = modules | {'bootstrap/host.txt', 'bootstrap/zero/birth.form',
                      'bootstrap/registers-seed.form'}
    files = cold | {'LICENSE', 'README.md', 'form', 'config/runtime-policies.json',
                    'bootstrap/pipeline.form', 'bootstrap/stage1.form',
                    'docs/FORM-BARE.md', 'docs/FORM-COLD.md', 'docs/FORM-MONITOR.md'}
    files.update(f'bootstrap/{name}.sha256' for name in
                 ('form', 'compiler', 'native', 'replay', 'stage2'))
    files.update(f'bootstrap/zero/{name}.{ext}' for name in ('virt', 'monitor')
                 for ext in ('hex', 'S'))
    files.update(f'examples/{name}.form' for name in ('double', 'image', 'mixed', 'simd'))
    for path in git('ls-tree', '-rz', '--name-only', commit, '--', 'FormLang').split(b'\0'):
        if re.fullmatch(rb'FormLang/[^/]+\.form', path):
            if not re.fullmatch(rb'FormLang/[A-Za-z_][A-Za-z0-9_]*\.form', path):
                raise AssertionError(path)
            files.add(path.decode('ascii'))
    entries = {path: read('docs/FORM-KIT.md' if path == 'README.md' else path)
               for path in sorted(files)}
    manifest = b''.join(f'{sha256(data).hexdigest()}  {path}\n'.encode('ascii')
                        for path, data in entries.items())
    entries['KIT.sha256'] = manifest
    entries['REVISION'] = sha256(manifest).hexdigest().encode() + b'\n'
    return entries, cold


def fixed_block(raw, out):
    # Queue codes in reading order, then reverse each completed wire byte.
    reverse = bytes(int(f'{x:08b}'[::-1], 2) for x in range(256))
    pending, width = 0b110, 3  # final, fixed
    pos = 0
    while pos < len(raw):
        n = 0
        if pos:
            while n < 10 and pos + n < len(raw) and raw[pos+n] == raw[pos-1]:
                n += 1
        if n >= 3:
            code, bits = (n - 2) << 5, 12  # length followed by distance one
            pos += n
        else:
            x = raw[pos]
            code, bits = (x + 48, 8) if x <= 143 else (x + 256, 9)
            pos += 1
        pending = (pending << bits) | code
        width += bits
        while width >= 8:
            width -= 8
            out.append(reverse[pending >> width])
            pending &= (1 << width) - 1
    # Seven zero end bits, then only enough zeros to complete the last byte.
    out.append(reverse[pending << (8 - width)])
    if width > 1:
        out.append(0)


def fixed_controls():
    for raw, expected in [(b'', '0300'), (bytes([0, 143, 144, 255]), '63e89ff01f00'),
                          (b'A' * 3, '7374740400'), (b'A' * 4, '73040200'),
                          (b'A' * 11, '73440000'), (b'A' * 14, '734400200000')]:
        wire = bytearray()
        fixed_block(raw, wire)
        if wire.hex() != expected or zlib.decompress(wire, -15) != raw:
            raise AssertionError((raw, wire.hex()))


def canonical(entries):
    # Reference USTAR headers and payload padding, without tarfile's extra
    # 10 KiB record padding. Gzip uses canonical uncompressed DEFLATE blocks.
    tar = bytearray()
    for name in sorted(entries):
        header = tarfile.TarInfo(PREFIX + name)
        header.mode = 0o755 if name == 'form' else 0o644
        header.size = len(entries[name])
        tar.extend(header.tobuf(format=tarfile.USTAR_FORMAT))
        tar.extend(entries[name])
        tar.extend(bytes(-header.size % 512))
    tar.extend(bytes(1024))
    if len(tar) > 9_830_400:
        raise AssertionError('kit exceeds tar capacity')
    gzip = bytearray.fromhex('1f 8b 08 00 00 00 00 00 00 03')
    fixed_block(tar, gzip)
    if len(gzip) + 8 > 8_388_608:
        raise AssertionError('kit exceeds gzip capacity')
    gzip.extend(struct.pack('<II', zlib.crc32(tar), len(tar)))
    return gzip


def unpack(archive, kit, expected):
    if stat.S_IMODE(archive.stat().st_mode) != 0o644:
        raise AssertionError('wrong archive mode')
    data = archive.read_bytes()
    if data != canonical(expected):
        raise AssertionError('not the exact independently encoded Git snapshot')
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:gz') as tar:
        if tar.getnames() != [PREFIX + name for name in sorted(expected)]:
            raise AssertionError('unexpected, missing or reordered archive members')
        for item in tar:
            name = item.name[len(PREFIX):]
            if (not item.isreg() or item.uid or item.gid or item.mtime or
                    item.mode != (0o755 if name == 'form' else 0o644) or
                    tar.extractfile(item).read() != expected[name]):
                raise AssertionError(item.name)
            target = kit / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(expected[name])
            target.chmod(item.mode)
    print(f'PASS committed snapshot: {len(expected)} files, {len(data)} bytes, {sha256(data).hexdigest()}', flush=True)


def cold_controls(work, kit, entries, names):
    root = work/'texts'
    for path in names:
        dest = root/path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(entries[path])
    def export(path, error=None):
        run(root, '--cold-input', path, error=error, executable=kit/'form')
    export('inputs')
    expected = b''.join(path.encode('ascii') + b'\0' + entries[path] + b'\0'
                        for path in sorted(names)) + b'\0'
    if (root/'inputs').read_bytes() != expected:
        raise AssertionError('source-only export mismatch')
    export('inputs', 'must be a new file')
    for path, replacement in [('bootstrap/host.txt', entries['bootstrap/host.txt'] + b'\n'),
                              ('bootstrap/zero/birth.form', b''),
                              ('bootstrap/linux.form', b'x\0'),
                              ('bootstrap/linux.form', b'\xff'),
                              ('bootstrap/linux.form', b' ' * 131072),
                              ('bootstrap/registers-seed.form', None)]:
        target = root/path
        target.unlink()
        if replacement is None:
            target.symlink_to('native.form')
        else:
            target.write_bytes(replacement)
        export('bad', 'invalid cold input')
        if (root/'bad').exists():
            raise AssertionError('published untransportable source')
        target.unlink()
        target.write_bytes(entries[path])
    print('PASS tool-free source export, changed table, size, empty, NUL, ASCII and symlink controls', flush=True)


def refuse(kit, work):
    target = work/'results'
    target.mkdir()
    candidate = target/'new'
    # No existing destination may be replaced, including dangling symlinks.
    candidate.write_bytes(b'old')
    old = candidate.stat()
    run(kit, '--package', 'KIT.sha256', candidate, error='must be a new file')
    if candidate.read_bytes() != b'old' or not os.path.samestat(old, candidate.stat()):
        raise AssertionError('existing artifact replaced')
    candidate.unlink()
    candidate.symlink_to('missing')
    run(kit, '--snapshot', candidate, error='must be a new file')
    if os.readlink(candidate) != 'missing':
        raise AssertionError('dangling link replaced')
    candidate.unlink()
    def rejected(*args, why, **kwargs):
        run(kit, *args, candidate, error=why, **kwargs)
        if list(target.iterdir()):
            raise AssertionError(('output or stale staging directory', list(target.iterdir())))
    proof = kit/'FormLang/Kernel.form'
    proof.rename(kit/'saved')
    rejected('--snapshot', why='missing required proof root')
    (kit/'saved').rename(proof)
    for path in ['config/runtime-policies.json', 'FormLang/ReleaseWitness.form']:
        file = kit/path
        data = file.read_bytes()
        file.write_bytes(data + b'\n')
        rejected('--snapshot', why='release source differs')
        file.write_bytes(data)
    (kit/'form').rename(kit/'running')
    (kit/'form').write_bytes(b'not an executable')
    rejected('--snapshot', why='differs from the running executable', executable='./running')
    (kit/'running').replace(kit/'form')
    bad = kit/'bad'
    bad.write_bytes((kit/'KIT.sha256').read_bytes() + b'\n')
    rejected('--package', 'bad', why='manifest does not match')
    bad.unlink()
    # A perfectly matching manifest is not a proof. Validation must execute
    # the extracted third host, reject this first root and clean up its tree.
    with (kit/'FormLang/A.form').open('x') as invalid:
        invalid.write('theorem invalid : forall (P : Prop), P by term Prop\n')
    rejected('--package', 'KIT.sha256', why='manifest does not match')
    run(kit, '--snapshot', 'invalid.sha256')
    rejected('--package', 'invalid.sha256', why='extracted bootstrap')
    print('PASS no-clobber, missing root, changed registry/proof, wrong host, stale manifest, bad proof and cleanup', flush=True)


def test(work):
    fixed_controls()
    archive = work/'committed kit.tar.gz'
    log = subprocess.check_output([ROOT/'scripts/package-form.sh', archive], cwd=work, text=True)
    match = re.search(r'^Form development kit from ([0-9a-f]+)$', log, re.MULTILINE)
    if not match:
        raise AssertionError(log)
    print('Testing commit', match[1], flush=True)
    entries, cold = snapshot(match[1])
    kit = work/'unpacked'
    unpack(archive, kit, entries)
    cold_controls(work, kit, entries, cold)
    run(kit, '--snapshot', '../reviewed')
    if (work/'reviewed').read_bytes() != entries['KIT.sha256']:
        raise AssertionError('extracted inventory does not reproduce')
    # Work on a separate tree while the valid reference kit republishes.
    copy = work/'negative'
    shutil.copytree(kit, copy)
    with subprocess.Popen(['./form', '--package', 'KIT.sha256', '../repacked'],
                          cwd=kit, env={}) as repack:
        try:
            refuse(copy, work)
            if repack.wait(timeout=1200) or (work/'repacked').read_bytes() != archive.read_bytes():
                raise AssertionError('standalone republication changed bytes')
        finally:
            if repack.poll() is None:
                repack.kill()
    print('PASS empty-environment Form-only republication, byte identical')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        test(Path(tmp).resolve())
