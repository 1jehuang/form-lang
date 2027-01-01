#!/usr/bin/env python3
"""External interoperability checks for the Form-only distribution and cold input.

The one Git adapter selects a commit. All calls to the extracted executable
use an empty environment, and the tests never extract unverified paths.
"""
import argparse
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import struct
import subprocess
import sys
import tarfile
import tempfile
import zipfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'form-linux-x86_64/'
GZIP_LIMIT = 36 * 1024 * 1024
TAR_LIMIT = 40 * 1024 * 1024


def run(kit, *args, error=None, executable='./form'):
    result = subprocess.run([executable, *args], cwd=kit, env={}, capture_output=True,
                            text=True, timeout=5400 if args[0] in ('--audit', '--package') else 1200)
    if (result.returncode != (0 if error is None else 1) or
            (error is not None and error not in result.stderr)):
        raise AssertionError((args, result.returncode, result.stdout[-500:], result.stderr))
    return result.stdout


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
    files.update(f'examples/{name}.form' for name in ('add', 'double', 'image', 'mixed', 'simd'))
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
    # 10 KiB record padding. Encode a single fixed-code block.
    tar = bytearray()
    for name in sorted(entries):
        header = tarfile.TarInfo(PREFIX + name)
        header.mode = 0o755 if name == 'form' else 0o644
        header.size = len(entries[name])
        tar.extend(header.tobuf(format=tarfile.USTAR_FORMAT))
        tar.extend(entries[name])
        tar.extend(bytes(-header.size % 512))
    tar.extend(bytes(1024))
    if len(tar) > TAR_LIMIT:
        raise AssertionError('kit exceeds tar capacity')
    gzip = bytearray.fromhex('1f 8b 08 00 00 00 00 00 00 03')
    fixed_block(tar, gzip)
    if len(gzip) + 8 > GZIP_LIMIT:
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
    return data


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


def codec_controls(work, kit, commit):
    # Only a private test host has direct entry points for 40 and 42. The
    # release and republication paths above and below never run this driver.
    root = work/'codec'
    shutil.copytree(kit/'bootstrap', root/'bootstrap')
    (root/'bootstrap/driver.form').write_bytes(git('cat-file', 'blob', f'{commit}:scripts/KitProbe.form'))
    run(root, '--rebuild', 'probe', executable=kit/'form')
    (root/PREFIX).mkdir()
    payload = root/PREFIX/'a'
    wire = root/'wire'

    def call(mode, rc):
        result = subprocess.run(['./probe', mode, PREFIX+'a', PREFIX+'b', 'wire'],
                                cwd=root, env={}, capture_output=True, timeout=90)
        if result.returncode != rc or result.stdout or result.stderr:
            raise AssertionError((mode, rc, result))

    def pack(data, rc=0):
        payload.write_bytes(data)
        wire.unlink(missing_ok=True)
        call('C', rc)
        if rc == 0:
            return wire.read_bytes()
        if wire.exists():
            raise AssertionError('published rejected archive')

    data = bytes(range(256))
    good = pack(data)
    if good != canonical({'a': data, 'b': data}):
        raise AssertionError('literal or repeat encoding')
    call('D', 0)
    # The 1280 trailing zeros end with distance-1 runs of 10 and 9.
    # Swap them. This is still a valid gzip with identical tar and CRC.
    bits = ''.join(f'{x:08b}'[::-1] for x in good[10:-8])
    ten, nine = '000100000000', '000011100000'
    pos = bits.rindex(ten + nine)
    bits = bits[:pos] + nine + ten + bits[pos+24:]
    swapped = bytes(int(bits[i:i+8][::-1], 2) for i in range(0, len(bits), 8))
    alternate = good[:10] + swapped + good[-8:]
    if zlib.decompress(alternate, 31) != zlib.decompress(good, 31):
        raise AssertionError('invalid control')
    for bad in (alternate, good[:10] + b'\0' + good[11:], good[:-8] + b'\0' + good[-8:],
                good[:-9] + good[-8:], good[:-8] + bytes(4) + good[-4:], good[:-4] + bytes(4)):
        wire.write_bytes(bad)
        call('D', 5)
    wire.write_bytes(good)
    payload.write_bytes(data[::-1])
    call('D', 5)

    # Aim the middle of the eight-byte trailer at a 512 KiB window edge.
    edge = 512 * 1024
    pairs = (edge // 2 - 512) // 2
    base = b'xy' * pairs
    extra = (edge + 4 - len(canonical({'a': base, 'b': base}))) * 4
    data = b'\x90y' * extra + base[2*extra:]
    crossing = pack(data)
    if len(crossing) != edge + 4 or crossing != canonical({'a': data, 'b': data}):
        raise AssertionError('split gzip trailer')
    call('D', 0)
    for offset in (edge - 1, edge):
        bad = bytearray(crossing)
        bad[offset] ^= 1
        wire.write_bytes(bad)
        call('D', 5)

    # A greedy ten-byte copy consumes nine bytes in the next raw window.
    data = b'ab' * ((edge - 512 - 2) // 2) + b'c' * 11 + b'd'
    if pack(data) != canonical({'a': data, 'b': data}):
        raise AssertionError('run crossing raw tar window')
    call('D', 0)

    # A partial packed word beyond the first expansion window. Keep the
    # wire intact and change only the last byte of the expected original.
    data = bytes(range(256)) * (edge // 256) + b'abc'
    if pack(data) != canonical({'a': data, 'b': data}):
        raise AssertionError('partial original word')
    call('D', 0)
    payload.write_bytes(data[:-1] + b'd')
    call('D', 5)

    # Two identical members, two headers, two terminal records. Overflow
    # by one payload byte requires another record, despite ample wire space.
    n = (TAR_LIMIT - 2048) // 2
    full = pack(bytes(n))
    if full[-4:] != struct.pack('<I', TAR_LIMIT) or len(zlib.decompress(full, 31)) != TAR_LIMIT:
        raise AssertionError('raw archive limit')
    call('D', 0)
    wire.write_bytes(full[:-1] + b'\0')
    call('D', 5)
    pack(bytes(n+1), 4)
    # Replacing four alternating literals in both copies adds eight bits
    # without introducing a run or changing file sizes or header fields.
    pairs = (GZIP_LIMIT // 2 - 512) // 2
    extra = (GZIP_LIMIT - len(pack(b'xy' * pairs))) * 4
    if not 0 < extra < pairs - 4:
        raise AssertionError('unexpected wire margin')
    data = b'\x90y' * extra + b'xy' * (pairs - extra)
    wire_data = pack(data)
    if len(wire_data) != GZIP_LIMIT or len(zlib.decompress(wire_data, 31)) != 2*len(data)+2048:
        raise AssertionError('encoded archive limit')
    call('D', 0)
    wire.write_bytes(wire_data + b'\0')
    call('D', 2)
    pack(data[:-8] + b'\x90y'*4, 4)
    print('PASS fixed-wire canonicality, corruption, exact and overflowing tar and gzip limits', flush=True)


def model_inventory(kit, gate):
    names, = re.findall(r'sha256sum -- FormLang/\{([A-Za-z0-9_,]+)\}\.form', gate)
    pins = names.split(',')
    modules = set(pins) - {'ModelIndex'}
    if len(pins) != len(modules) + 1 or 'ModelIndex' not in pins or 'ProgramBound' not in modules:
        raise AssertionError('invalid kernel model inventory')
    lib = kit/'FormLang'
    order = ['ProgramBound', *sorted(modules - {'ProgramBound'})]
    if (lib/'ModelIndex.form').read_bytes() != b''.join(f'import {m}\n'.encode() for m in order):
        raise AssertionError('model imports differ from kernel inventory')
    for name in [*order, 'AccountSum']:
        for line in (lib/f'{name}.form').read_text().splitlines():
            fields = line.split('#', 1)[0].split()
            if fields[:1] == ['import'] and (len(fields) != 2 or fields[1] not in modules):
                raise AssertionError(('unindexed import', name, line))


def model_control(work, kit):
    for root, witnesses in [('AccountSum', ('account', 'paUsage', 'paPrice', 'paReadY', 'paWriteResult')),
                            ('ModelIndex', ('paAccounted', 'exDeniedFault', 'pxConservation',
                                            'sqFrom', 'sqAccounted', 'sdStable', 'sdDemoCharge'))]:
        checked = run(kit, '--check', f'FormLang/{root}.form').splitlines()
        for name in witnesses:
            if checked.count(f'checked {name} by term') != 1:
                raise AssertionError((root, name))
    source = 'examples/double.form'
    image = work/'double.bin'
    run(kit, '--kind', 'rows', source, image)
    rows = [line for line in run(kit, '--model', source).splitlines() if line.startswith('pc=')]
    words = list(struct.iter_unpack('<4Q', image.read_bytes()))
    if not words or len(words) != len(rows):
        raise AssertionError('model row count differs from image')
    for pc, (row, values) in enumerate(zip(rows, words)):
        expected = ' '.join(f'0x{x:016x}' for x in values)
        if not row.startswith(f'pc={pc}: ') or row.partition(' | ')[2] != expected:
            raise AssertionError((pc, row, values))


def model_refusal(kit, candidate):
    for name in ('SystemExample', 'SystemAccount'):
        reject_model_change(kit, candidate, kit/f'FormLang/{name}.form')


def reject_model_change(kit, candidate, path):
    original = path.read_bytes()
    try:
        path.unlink()
        for replacement in (None, b'theorem unrelated : P -> P by logic intro; exact 1\n'):
            if replacement is not None:
                path.write_bytes(replacement)
                run(kit, '--check', path)
            run(kit, '--snapshot', candidate, error='missing required proof root')
            if list(candidate.parent.iterdir()):
                raise AssertionError('published incomplete or substituted model')
    finally:
        path.write_bytes(original)
    run(kit, '--snapshot', candidate)
    if candidate.read_bytes() != (kit/'KIT.sha256').read_bytes():
        raise AssertionError('restored model inventory differs')
    candidate.unlink()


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
    model_refusal(kit, candidate)
    proof = kit/'FormLang/Kernel.form'
    proof.rename(kit/'saved')
    rejected('--snapshot', why='missing required proof root')
    (kit/'saved').rename(proof)
    seal = kit/'FormLang/ReleaseSeal.form'
    seal.rename(kit/'saved')
    rejected('--snapshot', why='release source differs')
    (kit/'saved').rename(seal)
    for path in ['config/runtime-policies.json', 'FormLang/ReleaseWitness.form',
                 'FormLang/ReleaseSeal.form']:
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


def mismatched_policy(kit, work):
    # Both ADD architectures exist in the same checked closure. Give the
    # wrong selection a fresh registry, checker and manifest, not stale pins.
    trial = work / 'swapped'
    shutil.copytree(kit, trial)
    registry = trial / 'config/runtime-policies.json'
    policies = json.loads(registry.read_bytes())
    policies['form-isa/double-u64/v1']['architecture'] = 'addArch'
    registry.write_text(json.dumps(policies))
    table = trial / 'bootstrap/host.txt'
    stamp = sha256(registry.read_bytes()).hexdigest()
    text, count = re.subn(r'(?m)^188 [0-9a-f]{64}$', '188 ' + stamp, table.read_text())
    if count != 1:
        raise AssertionError('registry pin')
    table.write_text(text)
    run(trial, '--rebuild', 'checker')
    (trial / 'checker').replace(trial / 'form')
    digest = sha256((trial / 'form').read_bytes()).hexdigest()
    (trial / 'bootstrap/form.sha256').write_text(f'{digest}  form\n')
    run(trial, '--check', 'FormLang/ReleaseAdd.form')
    run(trial, '--snapshot', 'wrong.sha256')
    outputs = work / 'refused-kit'
    outputs.mkdir()
    run(trial, '--package', 'wrong.sha256', outputs / 'bad.tar.gz', error='extracted bootstrap')
    if list(outputs.iterdir()):
        raise AssertionError('published mismatched policy or left a staging directory')
    print('PASS extracted kit refuses freshly pinned architecture mismatch', flush=True)


def gpu_control(work, kit):
    # No ICD or Python shader generator in the target. Use only the
    # extracted host, the shipped Form library and the normal publisher.
    out = work/'group.cl'
    src = 'FormLang/GpuExample.form'
    run(kit, '--check', '--kind', 'opencl', src)
    run(kit, '--kind', 'opencl', src, out)
    original = out.read_bytes()
    if sha256(original).hexdigest() != 'fd3d0d9efaf4813ca3c56925392ffbab6535e64500bc33c61f83015f0a9becbf':
        raise AssertionError('wrong checked GPU artifact')
    bad = kit/'FormLang/BeforePublish.form'
    with bad.open('xb') as f:
        f.write((kit/src).read_bytes().replace(b'gpuBarrier', b''))
    try:
        run(kit, '--kind', 'opencl', bad, out, error='kernel_safe failed type checking')
        if out.read_bytes() != original:
            raise AssertionError('unpublished shared read replaced GPU artifact')
    finally:
        bad.unlink()
    print('PASS standalone GPU source and shared-memory rejection', flush=True)


def cost_control(kit):
    # Use the extracted host and shipped proofs only. Never run guest code.
    for name, expected in [
        ('ResultSum', 'instructions=1 loads=0 stores=0 branches=0 flushes=0'),
        ('ResultLoop', 'n = input.r0\n  instructions=7+8*n loads=0 stores=0 branches=2+3*n flushes=0'),
    ]:
        report = run(kit, '--cost', 'FormLang/' + name + '.form')
        if expected not in report:
            raise AssertionError((name, report))
    for homes, counts in [('6:rax,7:r10', (16, 56, 48)), ('stack', (38, 32, 232))]:
        report = run(kit, '--cost', '--object', 'leaf', '--return', '6',
                     '--homes', homes, 'FormLang/ProgramLeaf.form')
        if 'native_instructions=%d native_read_bytes=%d native_write_bytes=%d ' % counts not in report:
            raise AssertionError((homes, report))


def indexed_control(work, kit):
    doc = (kit/'README.md').read_bytes().split(b'## Compose indexed proofs\n')[1]
    source, = re.findall(rb'```text\n(.*?)```', doc.split(b'\n## ', 1)[0], re.S)
    path = work/'Walk.form'
    path.write_bytes(source)
    run(kit, '--check', path)
    path.write_bytes(source.replace(b'S j) stays', b'S j) (@stays S i)'))
    run(kit, '--check', path, error='once failed type checking')
    print('PASS indexed proof tutorial, wrong tail index rejected', flush=True)


def reset_control(kit):
    # Both faults leave every instruction and row theorem untouched. Check
    # the statements against the actual proofs in a private extracted copy.
    root = 'FormLang/KernelReset.form'
    log = run(kit, '--check', '--kind', 'rows', root)
    if log.splitlines().count('checked reset_contract by term') != 1:
        raise AssertionError('missing checked reset contract')
    for module, old, new, failed in [
            ('ResetCost', 'addN 5 (timesI n 5)', 'addN 4 (timesI n 5)', 'resetPrice'),
            ('ResetRange', 'LtN j (addN b n)', 'LeN j (addN b n)', 'resetEmpty')]:
        path = kit/'FormLang'/f'{module}.form'
        text = path.read_text(encoding='ascii')
        if old not in text:
            raise AssertionError(f'missing reset mutation: {old}')
        try:
            path.write_text(text.replace(old, new), encoding='ascii')
            run(kit, '--check', '--kind', 'rows', root, error=f'{failed} failed type checking')
        finally:
            path.write_text(text, encoding='ascii')
    print('PASS reset contract, missing final test charge and inclusive end rejected', flush=True)


def architecture_control(work, kit):
    # Use exactly the two files and pin shipped to a user of the extracted kit.
    doc = (kit/'README.md').read_bytes().split(b'## Require an architecture check\n')[1]
    example = doc.split(b'\n## ', 1)[0]
    source, model = re.findall(rb'```text\n(.*?)```', example, re.S)
    root = work/'architecture'
    root.mkdir()

    def digest(raw):
        return sha256(b'A\0' + raw + b'\0').hexdigest().encode()

    def assemble(plan, error=None):
        (root/'Model.form').write_bytes(plan)
        pin = '2:' + sha256(plan).hexdigest() + ' A'
        if not error and f"./form --assembly --architecture '{pin}' A.form A.s\n".encode() not in example:
            raise AssertionError('tutorial command does not match its architecture')
        report = run(root, '--cost', '--architecture', pin, 'A.form',
                     executable=kit/'form', error=error)
        if error:
            if 'work ' in report:
                raise AssertionError('rejected architecture reported work')
        else:
            excerpt, = re.findall(rb'```console\n(.*?)```', example, re.S)
            if (f"./form --cost --architecture '{pin}' A.form\n".encode() not in example
                    or excerpt.decode() not in report
                    or 'work fetch instructions=20 local_frame_bytes=16 stack_bytes=64\n' not in report
                    or 'row 1 instructions=3 call=readSlot next=2 ops=SCm effects=rcw\n' not in report
                    or 'work readSlot instructions=10 local_frame_bytes=16 stack_bytes=32\n' not in report):
                raise AssertionError(('wrong tutorial work composition', report))
        run(root, '--assembly', '--architecture', pin, 'A.form', 'A.s',
            executable=kit/'form', error=error)
        return pin, report

    original = root/'A.form'
    assembly = root/'A.s'
    original.write_bytes(source)
    pin, ledger = assemble(model)
    expected = assembly.read_bytes()
    args = ('--architecture', pin, 'A.form')
    batch = root/'out'
    batch.mkdir()
    receipt = run(root, '--assembly-set', *args, 'out', executable=kit/'form')
    if (list(batch.iterdir()) != [batch/'A.s'] or (batch/'A.s').read_bytes() != expected
            or not receipt.endswith(ledger)):
        raise AssertionError('batch differs from assembly or work ledger')
    (batch/'A.s').unlink()
    combined = run(root, '--model', *args, executable=kit/'form').encode()
    if combined != f'assembly 1 {len(expected)}\n'.encode() + expected + ledger.encode():
        raise AssertionError('system model differs from assembly or work ledger')
    if not expected or model.count(digest(source)) != 1 or source.count(b'load64 p 0') != 1:
        raise AssertionError('missing example output, source pin or load')
    changed = source.replace(b'load64 p 0', b'load64 p 8')
    original.write_bytes(changed)
    for plan, error in ((model, 'architecture source closure differs'),
                        (model.replace(digest(source), digest(changed)),
                         'declaration ArchFlow_readSlot failed type checking')):
        changed_pin, _ = assemble(plan, error)
        run(root, '--assembly-set', '--architecture', changed_pin, 'A.form', 'out',
            executable=kit/'form', error=error)
        if list(batch.iterdir()):
            raise AssertionError('rejected set emitted assembly')
        if assembly.read_bytes() != expected:
            raise AssertionError('rejected tutorial build overwrote the original assembly')
    print('PASS pinned kit example, stale source and re-pinned wrong load rejected', flush=True)


def bound_control(work, kit):
    output = work/'loop.bin'
    loop = 'FormLang/BoundLoop.form'
    run(kit, '--kind', 'form', loop, output)
    expected = struct.pack('<16Q', 0, 0, 1, 0, 6, 0, 0, 3, 0, 0, 0, 0, 7, 1, 2, 0)
    if output.read_bytes() != expected:
        raise AssertionError('unexpected bounded loop image')
    report = run(kit, '--cost', 'FormLang/BoundBranch.form')
    if not all(f'instructions={n} ' in report for n in (1, 2)):
        raise AssertionError(report)

    # Keep imports beside the mutant and distinguish a rewrite of the same image.
    bad = 'FormLang/BadLoop.form'
    output.write_bytes(b'keep')
    try:
        (kit/bad).write_text((kit/loop).read_text().replace('mk five', 'mk four'))
        run(kit, '--kind', 'form', bad, output,
            error=f'{bad}:14: declaration boundCorrect failed type checking')
        if output.read_bytes() != b'keep':
            raise AssertionError('rejected loop replaced output')
    finally:
        (kit/bad).unlink(missing_ok=True)


def release_control(work, kit):
    # Use the unpacked library and host, not the checkout or a Lean cache.
    run(kit, '--check', 'FormLang/SysRelease.form')
    asm = work/'asm.form'
    asm.write_text('A 1 1 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n')
    run(kit, '--kind', 'rows', 'examples/image.form', work/'native.bin')
    run(kit, '--kind', 'rows', asm, work/'asm.bin')
    if (work/'native.bin').read_bytes() != (work/'asm.bin').read_bytes():
        raise AssertionError('portable ADD images differ')

    candidate, bundle = work/'toy.bin', work/'toy.zip'
    candidate.write_bytes(b'\x01\x00')
    args = [bundle, '--spec', 'demo-copy/toy-v6/exact-scope',
            '--certificate', 'ReleaseWitness.demoLiteral']
    log = run(kit, '--publish', candidate, *args)
    if 'checked sealedArchitecture by term' not in log.splitlines():
        raise AssertionError('missing toy architecture check')
    with zipfile.ZipFile(bundle) as archive:
        if json.loads(archive.read('manifest.json'))['contract']['architecture'] != 'demoArch':
            raise AssertionError('wrong toy architecture')
    expected = bundle.read_bytes()
    for other in (work/'native.bin', work/'asm.bin'):
        run(kit, '--publish', other, *args, error='two-byte toy candidate')
        if bundle.read_bytes() != expected:
            raise AssertionError('ADD under the wrong spec replaced the toy release')
    print('PASS standalone toy proof, equal ADD images, cross-spec publication refused', flush=True)


def add_control(work, kit):
    spec, cert = 'form-isa/add-u64/v1', 'ReleaseAdd.addLiteral'
    args = ['--spec', spec, '--certificate', cert]
    built, replay = work/'add.zip', work/'replay.zip'
    # The kit ships the compiler sources, not bootstrap/native.elf.
    # Neither normal admission nor the verified ISA build needs that seed.
    candidate = work/'add.bin'
    run(kit, '--check', 'examples/image.form', error='missing implementation proof for whole program')
    run(kit, '--check', 'examples/add.form')
    run(kit, 'examples/add.form', candidate, '--reference', work/'native.bin')
    if candidate.read_bytes() != struct.pack('<4Q', 1, 2, 0, 1):
        raise AssertionError('wrong standalone Form ISA program')
    outputs = work/'compilers'
    run(kit, '--bootstrap', outputs)
    # Keep the extracted tree's cleanup allowlist in sync with --bootstrap.
    expected = {name: stat.S_IFREG | 0o700 for name in ('form2', 'form3')}
    for name in ('native2.elf', 'native3.elf', 'pipeline.elf', 'compiler2.bin',
                 'compiler3.bin', 'stage1.ser', 'stage2.bin', 'stage3.bin', 'form3.isa'):
        expected[name] = stat.S_IFREG | 0o600
    actual = {p.name: p.lstat().st_mode for p in outputs.iterdir()}
    if actual != expected:
        raise AssertionError(('bootstrap inventory or permissions', actual))
    run(kit, '--rebuild', work/'rebuilt')
    if ((work/'rebuilt').read_bytes() != (kit/'form').read_bytes() or
            (work/'rebuilt.isa').read_bytes() != (outputs/'form3.isa').read_bytes()):
        raise AssertionError('standalone host or ISA rebuild differs')
    # Check the actual standalone ELF, ISA and extracted Form proofs before
    # --dist can retain either archive. No scripts are installed in the kit.
    subprocess.run([sys.executable, '-IB', ROOT/'scripts/check-linux-image.py',
                    '--root', kit, outputs/'form3'], check=True, timeout=300)
    log = run(kit, '--build', 'examples/image.form', built, *args,
              '--rv64-seed', work/'compilers/native3.elf')
    if not {'checked addLiteral by term', 'checked sealedArchitecture by term'} <= set(log.splitlines()):
        raise AssertionError('missing ADD literal or architecture proof')
    with zipfile.ZipFile(built) as archive:
        image = archive.read('artifact.bin')
        manifest = json.loads(archive.read('manifest.json'))
        if (image != struct.pack('<4Q', 1, 2, 0, 1) or image != (work/'native.bin').read_bytes()
                or manifest['spec'] != spec or manifest['certificate'] != cert
                or manifest['contract']['architecture'] != 'addArch'
                or b'RImplements addArch sealedBytes' not in archive.read('FormLang/Witness.form')
                or manifest['trusted_axioms'] != [] or manifest['sha256'] != sha256(image).hexdigest()):
            raise AssertionError('wrong wrapping ADD artifact or certificate')
    if candidate.read_bytes() != image:
        raise AssertionError('verified program and seeded build differ')
    run(kit, '--publish', candidate, replay, *args)
    expected = built.read_bytes()
    if replay.read_bytes() != expected:
        raise AssertionError('ADD replay differs from source build')
    run(kit, '--build', 'examples/add.form', replay, '--rv64-seed', outputs/'native3.elf')
    if replay.read_bytes() != expected:
        raise AssertionError('source contract and explicit certificate differ')
    for offset in (0, 8, 16, 24):
        changed = bytearray(image)
        changed[offset] ^= 1
        candidate.write_bytes(changed)
        run(kit, '--publish', candidate, replay, *args, error='refused')
        if replay.read_bytes() != expected:
            raise AssertionError('changed instruction replaced ADD certificate')
    candidate.write_bytes(image)
    run(kit, '--publish', candidate, replay, *args[:-1], 'ReleaseWitness.demoLiteral',
        error='refused')
    if replay.read_bytes() != expected:
        raise AssertionError('wrong certificate replaced ADD replay')
    print('PASS standalone wrapping ADD build, exact replay and rejection controls', flush=True)


def identity(host, stdout):
    rows = [line for line in host.split(b'\n') if line.startswith(b'015')]
    number = rb'(?:0|[1-9][0-9]*)'
    match = re.fullmatch(rb'015 Form (' + rb'\.'.join([number]*3) +
                         rb') \(Linux x86-64 host, RV64 development compiler and x86-64 SysV objects\)',
                         rows[0]) if len(rows) == 1 else None
    if not match or stdout != rows[0][4:] + b'\n':
        raise AssertionError(('invalid or inconsistent kit version', rows, stdout))
    return match[1].decode('ascii')


def require_new(dest):
    try:
        dest.lstat()
    except FileNotFoundError:
        return
    raise FileExistsError(dest)


def publish(dest, version, data):
    # Stage beside the destination under a stable, private parent.
    name = f'form-{version}-linux-x86_64.tar.gz'
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        stage = Path(tmp)
        (stage/name).write_bytes(data)
        (stage/'SHA256SUMS').write_bytes(f'{sha256(data).hexdigest()}  {name}\n'.encode('ascii'))
        require_new(dest)
        stage.rename(dest)


def distribution_controls(work):
    row = b'015 Form 1.2.3 (Linux x86-64 host, RV64 development compiler and x86-64 SysV objects)\n'
    version = identity(row, row[4:])
    for host in (b'', row + row, row.replace(b'1.2.3', b'01.2.3'), row.replace(b'.3 ', b' ')):
        try:
            identity(host, host[4:])
        except AssertionError:
            continue
        raise AssertionError('accepted invalid version')
    dest = work/'occupied'
    dest.mkdir()
    link = work/'dangling'
    link.symlink_to('absent')
    for path in (dest, link):
        try:
            publish(path, version, b'test')
        except FileExistsError:
            continue
        raise AssertionError('replaced existing destination')


def test(work):
    distribution_controls(work)
    fixed_controls()
    archive = work/'committed kit.tar.gz'
    log = subprocess.check_output([ROOT/'scripts/package-form.sh', archive], cwd=work, text=True)
    match = re.search(r'^Form development kit from ([0-9a-f]+)$', log, re.MULTILINE)
    if not match:
        raise AssertionError(log)
    print('Testing commit', match[1], flush=True)
    entries, cold = snapshot(match[1])
    kit = work/'unpacked'
    data = unpack(archive, kit, entries)
    result = subprocess.run(['./form', '--version'], cwd=kit, env={}, capture_output=True,
                            check=True, timeout=90)
    if result.stderr:
        raise AssertionError(result.stderr)
    version = identity(entries['bootstrap/host.txt'], result.stdout)
    print(f'version={version} tag=v{version} commit={match[1]}', flush=True)
    gate = git('cat-file', 'blob', f'{match[1]}:scripts/kernel/check-model.sh')
    model_inventory(kit, gate.decode())
    model_control(work, kit)
    gpu_control(work, kit)
    cost_control(kit)
    bound_control(work, kit)
    indexed_control(work, kit)
    architecture_control(work, kit)
    release_control(work, kit)
    add_control(work, kit)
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
            reset_control(copy)
            codec_controls(work, kit, match[1])
            mismatched_policy(kit, work)
            refuse(copy, work)
            if (repack.wait(timeout=7200) or (work/'repacked').read_bytes() != data or
                    archive.read_bytes() != data):
                raise AssertionError('standalone republication changed bytes')
        finally:
            if repack.poll() is None:
                repack.kill()
    print('PASS empty-environment Form-only republication, byte identical')
    return version, data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--dist', type=Path, metavar='NEW_DIRECTORY',
                        help='retain validated kit and SHA256SUMS under a private parent')
    dist = parser.parse_args().dist
    if dist is not None:
        require_new(dist)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        version, data = test(Path(tmp).resolve())
    if dist is not None:
        publish(dist, version, data)
