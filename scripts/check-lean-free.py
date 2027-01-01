#!/usr/bin/env python3
"""Optional integration test. The system under test has no scripts or PATH tools."""
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
SPEC = 'demo-copy/toy-v6/exact-scope'


def check_publication(kit, name):
    """Exercise mode 3 on the rebuilt host, without mocking the publisher."""
    image = (kit/f'out/{name}.elf').read_bytes()
    if not image.startswith(b'\x7fELF'):
        raise AssertionError(f'{name}: expected a nonempty ELF')
    with tempfile.TemporaryDirectory(dir=kit/'out') as tmp:
        parent = Path(tmp)
        dest = parent/'program'
        old = parent/'prior'
        old.write_bytes(b'prior bytes')
        prior = old.lstat()
        args = ['./out/form3', '--kind', 'elf', f'examples/{name}.form', dest.relative_to(kit)]
        if name == 'simd':
            args.append('--unverified')

        def publish(limit, success):
            # Set only in the single-threaded test's child. Allow write to
            # report an error instead of terminating the host with SIGXFSZ.
            def restrict_file():
                signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
                resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))

            result = subprocess.run(args, cwd=kit, env={'PATH': ''}, capture_output=True,
                                    preexec_fn=restrict_file, timeout=240)
            if result.returncode != (0 if success else 1) or (
                    not success and result.stderr != b'file publication failed\n'):
                raise AssertionError((name, limit, result.returncode, result.stderr))

        def check_prior():
            if not os.path.samestat(old.lstat(), prior) or old.read_bytes() != b'prior bytes':
                raise AssertionError(f'{name}: publication changed the old inode or its contents')

        # A full write would fit. Neither a live nor a dangling symlink is
        # a regular destination, and neither link may be followed or replaced.
        for target in (old.name, 'missing'):
            dest.symlink_to(target)
            link = dest.lstat()
            publish(len(image), False)
            if (set(parent.iterdir()) != {old, dest} or not os.path.samestat(dest.lstat(), link)
                    or os.readlink(dest) != target):
                raise AssertionError(f'{name}: publication changed a symlink destination')
            check_prior()
            dest.unlink()

        for exists in (False, True):
            if exists:
                os.link(old, dest)
            for limit in (0, len(image) - 1):  # write error and short write
                publish(limit, False)
                if set(parent.iterdir()) != ({old, dest} if exists else {old}):
                    raise AssertionError(f'{name}: failed publication changed directory entries')
                if exists and not os.path.samestat(dest.lstat(), prior):
                    raise AssertionError(f'{name}: failed publication replaced the old inode')
                check_prior()

            publish(len(image), True)
            installed = dest.lstat()
            if (set(parent.iterdir()) != {old, dest} or os.path.samestat(installed, prior) or
                    not stat.S_ISREG(installed.st_mode) or stat.S_IMODE(installed.st_mode) != 0o600 or
                    dest.read_bytes() != image):
                raise AssertionError(f'{name}: wrong inode, mode or bytes after exact-limit install')
            check_prior()
            dest.unlink()


def cross_build(work):
    """Cross-build with the six reference control programs and all live resources.

    This is an executable comparison, not a proof of the reference driver.
    No legacy command mode is installed or selected by the frontend. The
    direct, current-source monitor test below is separate.
    """
    mount = work/'cold'
    tree = mount/'bootstrap'
    shutil.copytree(ROOT/'bootstrap', tree, ignore=shutil.ignore_patterns('*.elf'))
    roles = {'imports', 'parse', 'term', 'module', 'driver', 'compile'}
    if {p.name for p in (tree/'core').iterdir()} != {f'{role}.form' for role in roles}:
        raise AssertionError('unexpected set of cold control programs')
    for role in sorted(roles):
        shutil.copyfile(tree/f'core/{role}.form', tree/f'{role}.form')
    monitor = mount/'monitor'
    monitor.write_bytes(bytes.fromhex((tree/'zero/monitor.hex').read_text()))
    monitor.chmod(0o700)

    def rebuild(core, rebuilt):
        image = subprocess.run([monitor], cwd=mount, env={'PATH': ''}, stdout=subprocess.PIPE,
                               check=True, timeout=90).stdout
        core.write_bytes(image)
        core.chmod(0o700)
        # The running compiler is the isolated first stage. Its inputs here are
        # ALL the live sources, not the copies mounted for the monitor above.
        subprocess.run([core, '--rebuild', rebuilt, '--reference', 'form'], cwd=ROOT,
                       stdout=subprocess.PIPE, env={'PATH': ''}, timeout=90, check=True)
        if rebuilt.read_bytes() != (ROOT/'form').read_bytes():
            raise AssertionError('first stage did not reproduce the entire installed host')

    core = mount/'core'
    rebuild(core, mount/'rebuilt')
    # Fill a non-boot resource in the isolated first stage only. Its driver
    # must index through the last LF and leave room for the zero sentinel.
    table = tree/'host.txt'
    raw = table.read_bytes()
    if raw.count(b'\n843 ') != 1 or len(raw) > 49999:
        raise AssertionError('unexpected resource table')
    full = raw.replace(b'\n843 ', b'\n843 ' + b'x' * (49999 - len(raw)))
    if full != raw:
        table.write_bytes(full)
        rebuild(mount/'full', mount/'rebuilt-full')
    table.write_bytes(full.replace(b'\n843 ', b'\n843 x'))
    over = subprocess.run([monitor], cwd=mount, env={'PATH': ''}, capture_output=True, timeout=90)
    if over.returncode != 1 or over.stdout:
        raise AssertionError('oversize table did not fail before compiler emission')
    return core


def check(kit):
    def run(*args, ok=True, host='./form', fail_at=None, error=None):
        if fail_at is not None:
            error = f'declaration {fail_at} failed type checking'
        # The serial whole-library audit can exceed 15 minutes. This is a
        # wall-clock bound only; the compiler's per-proof budgets are unchanged.
        timeout = 7200 if args[0] == '--audit' else 240
        result = subprocess.run([host, *args], cwd=kit, env={'PATH': ''},
                                capture_output=True, text=True, timeout=timeout)
        if (result.returncode != (0 if ok and error is None else 1) or
                (error is not None and error not in result.stderr)):
            raise AssertionError((args, result.returncode, result.stdout[-500:], result.stderr))
        return result.stdout

    # Cold start with no Form executable, previously built ISA image or
    # RV64 ELF in the tree. Hex decoding is transport, not authentication.
    shutil.copytree(ROOT/'bootstrap', kit/'bootstrap',
                    ignore=shutil.ignore_patterns('*.elf'))
    monitor = kit/'monitor'
    monitor.write_bytes(bytes.fromhex((kit/'bootstrap/zero/monitor.hex').read_text()))
    monitor.chmod(0o700)
    cold = subprocess.run(['./monitor'], cwd=kit, env={'PATH': ''},
                          stdout=subprocess.PIPE, check=True, timeout=90).stdout
    if cold != (ROOT/'form').read_bytes():
        raise AssertionError('cold reconstruction differs from pinned host')
    with tempfile.TemporaryDirectory(dir=kit) as tmp:
        cross_build(Path(tmp))
    print('PASS: cold control programs rebuilt the exact live host with empty PATH', flush=True)
    seed = kit/'bootstrap/registers-seed.form'
    text = seed.read_bytes()
    seed.write_bytes(text + b'\n')
    changed = subprocess.run(['./monitor'], cwd=kit, env={}, capture_output=True, timeout=90)
    if changed.returncode <= 0 or changed.stdout:
        raise AssertionError('cold build did not reject a stale register assembler')
    # The host no longer needs even the raw assembler text. Its ordinary
    # bootstrap must derive that witness as well as both RV64 witnesses.
    seed.unlink()
    monitor.unlink()
    (kit/'form').write_bytes(cold)
    (kit/'form').chmod(0o700)
    run('--bootstrap', 'out')
    for name in ['native.elf', 'seed.elf', 'registers-seed.form']:
        path = kit/'bootstrap'/name
        fixture = (ROOT/'bootstrap'/name).read_bytes()
        path.write_bytes(fixture[:-1] + bytes([fixture[-1] ^ 1]))
        run('--bootstrap', 'stale', ok=False)
        path.unlink()
        path.symlink_to('absent')
        run('--bootstrap', 'stale', ok=False)
        path.unlink()
        if (kit/'stale').exists():
            raise AssertionError('invalid optional witness allowed publication')
        path.write_bytes(fixture)
    for folder, pattern in [('FormLang', '*.form'), ('examples', '*.form'),
                            ('config', 'runtime-policies.json')]:
        (kit/folder).mkdir()
        for path in (ROOT/folder).glob(pattern):
            shutil.copy2(path, kit/folder/path.name)
    run('--bootstrap', 'reference')
    run('--bootstrap', 'out', ok=False)
    if ({p.name: p.read_bytes() for p in (kit/'out').iterdir()} !=
            {p.name: p.read_bytes() for p in (kit/'reference').iterdir()}):
        raise AssertionError('bootstrap changed when historical witnesses were present')
    for names in [('form', 'out/form2', 'out/form3'),
                  ('bootstrap/native.elf', 'out/native2.elf', 'out/native3.elf'),
                  ('bootstrap/seed.elf', 'out/pipeline.elf'),
                  ('out/compiler2.bin', 'out/compiler3.bin'), ('out/stage2.bin', 'out/stage3.bin')]:
        data = [(kit/name).read_bytes() for name in names]
        if not data[0] or len(set(data)) != 1:
            raise AssertionError(names)
    # Check the actual third-generation ISA, not a separately assembled
    # example. The external harness supplies evidence, never a verdict to
    # the compiler. All invocations of Form still run with an empty PATH.
    subprocess.run([sys.executable, '-IB', ROOT/'scripts/check-linux-image.py',
                    '--root', kit, kit/'out/form3'], cwd=ROOT,
                   env={'PATH': '', 'JCODE_SCRATCH_DIR': str(kit)}, check=True, timeout=300)
    subprocess.run([sys.executable, '-B', ROOT/'scripts/check-kernel-head.py',
                    kit/'out/form3.isa', kit/'bootstrap/term.form'], cwd=ROOT,
                   env={'PATH': '', 'JCODE_SCRATCH_DIR': str(kit)}, check=True, timeout=240)
    # Leave the rebuilt hosts only their original text inputs throughout
    # the audit, evidence publication, and invalid-source controls.
    for name in ['native.elf', 'seed.elf', 'registers-seed.form']:
        (kit/'bootstrap'/name).unlink()
    for pin, name in [('compiler', 'compiler3.bin'), ('stage2', 'stage3.bin')]:
        if (kit/f'bootstrap/{pin}.sha256').read_text().strip() != sha256((kit/'out'/name).read_bytes()).hexdigest():
            raise AssertionError(name)
    run('--kind', 'serialized', 'bootstrap/stage1.form', 'out/replay', '--reference', 'out/stage1.ser', '--unverified')
    run('--kind', 'elf', 'examples/double.form', 'out/double.elf', host='./out/form3')
    run('--kind', 'elf', 'examples/simd.form', 'out/simd.elf', '--unverified', host='./out/form3')
    for name in ('double', 'simd'):
        check_publication(kit, name)
    print('PASS: scalar and vector host publication, symlink refusal, zero, short and exact file limits')
    run('--kind', 'elf', 'examples/simd.form', 'out/simd-again.elf', '--reference', 'out/simd.elf', '--unverified')
    run('--kind', 'rows', 'examples/simd.form', 'out/simd.bin', '--unverified', host='./out/form3')
    if (kit/'out/simd.bin').read_bytes()[:32] != struct.pack('<4Q', 16, 3, 0, 0):
        raise AssertionError('rebuilt host omitted the SIMD initialization record')
    run('--check', '--kind', 'rows', 'examples/image.form', host='./out/form3')
    # No script or PATH lookup may be needed to prepare a freestanding
    # application. Include only reachable sources and preserve spelling.
    client = kit/'Job.form'
    sibling = kit/'AA.form'
    root = kit/'Root.form'
    sibling.write_bytes(b'import A\n# an imported comment\n')
    (kit/'A.form').write_bytes(b'# leaf\n')
    client.write_bytes(b'import AA\nimport A\nL 1 42\n')
    root.write_bytes(b'# unrelated sibling\n')
    body = b''.join(name + b'\0' + data + b'\0' for name, data in [
        (b'A.form', (kit/'A.form').read_bytes()), (b'AA.form', sibling.read_bytes()),
        (b'Root.form', client.read_bytes())]) + b'\0'
    request = kit/'req'
    run('--bare-request', 'Job.form', 'req', host='./out/form3')
    expected = struct.pack('<QQ', 1, len(body)) + body
    if request.read_bytes() != expected:
        raise AssertionError('bare request did not capture the exact sibling closure')
    prior = request.stat()
    run('--bare-request', 'Job.form', 'req', ok=False)
    if not os.path.samestat(request.stat(), prior) or request.read_bytes() != expected:
        raise AssertionError('request export replaced a prior file')
    run('--kind', 'check', 'Job.form', 'badreq', ok=False)
    run('--bare-request', '--reference', 'req', 'Job.form', 'badreq', ok=False)
    for source in [b'import Root\n', b'import Missing\n', b'import Job\n',
                   b'', b'#\x00', b'#\xff', b' ' * 131073]:
        client.write_bytes(source)
        run('--bare-request', 'Job.form', 'badreq', ok=False)
    client.unlink()
    client.symlink_to('A.form')
    run('--bare-request', 'Job.form', 'badreq', ok=False)
    if (kit/'badreq').exists():
        raise AssertionError('invalid request published')
    # More than 128 KiB of imported proof source. Check and emission use
    # the same closure, even when referring to the real instruction image.
    copy = kit/'FormLang/ReflectedCopy.form'
    original = copy.read_text()
    args = ('--kind', 'rows', 'FormLang/ReflectedCopy.form', 'out/copy.bin')
    result = run(*args, host='./out/form3')
    image = kit/'out/copy.bin'
    expected = struct.pack('<8Q', 0, 2, 0, 0, 1, 1, 0, 2)
    required = ['source', 'payload', 'chain', 'build', 'world', 'copy']
    if (any(f'checked reflected_{name} by term\n' not in result for name in required)
            or image.read_bytes() != expected):
        raise AssertionError('wrong reflected copy or skipped execution proof')
    prior = image.stat()
    copy.write_text(original.replace('dst = src', 'dst = dst'))
    run(*args, ok=False)
    if not os.path.samestat(prior, image.stat()) or image.read_bytes() != expected:
        raise AssertionError('stale execution proof replaced output')
    copy.write_text(original)
    # The checked ADD is a real Sys build. Its terminal ECALL occupies a
    # second slot but does not contribute a second retirement.
    args = ('--kind', 'elf', 'FormLang/ReflectedSys.form', 'out/add.elf')
    result = run(*args, host='./out/form3')
    image = kit/'out/add.elf'
    blob = image.read_bytes()
    if ('checked add_retire by term\n' not in result or
            blob[0x5000:] != bytes.fromhex('33 83 52 00 73 00 00 00')):
        raise AssertionError('missing ADD proof or wrong scalar payload')
    prior = image.stat()
    report = kit/'FormLang/RvTwice.form'
    original = report.read_text()
    report.write_text(original.replace('ElfRetired r d w t w1 u w1', 'ElfRetired r d w t w1 u rv2', 1))
    run(*args, host='./out/form3', fail_at='twice_retire')
    if not os.path.samestat(prior, image.stat()) or image.read_bytes() != blob:
        raise AssertionError('false ADD retirement count replaced output')
    report.write_text(original)
    run('--check', 'FormLang/SelfHostExact.form')
    run('--check', 'FormLang/SysValidation.form')
    # Audit covers the normal order. The reverse order used to exhaust
    # the reduction budget when combining the scanner and ELF semantics.
    root = kit/'FormLang/SysRetire.form'
    original = root.read_text()
    imports, body = original.split('\n\n', 1)
    reverse = '\n'.join(reversed(imports.splitlines()))
    if reverse == imports:
        raise AssertionError('missing independent retirement imports')
    root.write_text(reverse + '\n\n' + body)
    result = run('--check', 'FormLang/SysRetire.form', host='./out/form3')
    for name in ('rv_observed_iff', 'elf_retire', 'sys_retire'):
        if f'checked {name} by term\n' not in result:
            raise AssertionError(f'skipped {name}')
    root.write_text(original)
    observation = kit/'FormLang/RvRealize.form'
    text = observation.read_text()
    observation.write_text(text.replace('q b n -> RvObserved S A obs idle retire p x q b n)',
                                        'q b n -> RvObserved S A obs idle retire p x q b (succN n))', 1))
    run('--check', 'FormLang/RvRealize.form', host='./out/form3', fail_at='rv_observed_iff')
    observation.write_text(text)
    roots = sorted(str(p.relative_to(kit)) for p in (kit/'FormLang').glob('*.form'))
    # Force multiple directory reads and verify the exact sorted inventory.
    for i in range(1200):
        (kit/'FormLang'/f'other{i}').touch()
    if run('--audit', host='./out/form3').splitlines() != [*(f'checking {r}' for r in roots), 'Form proof audit passed']:
        raise AssertionError('incorrect proof inventory')
    missing = kit/'FormLang/SelfHost.form'
    saved = missing.read_bytes()
    missing.unlink()
    run('--audit', host='./out/form3', ok=False)
    missing.write_bytes(saved)
    extra = kit/'FormLang/A.form'
    extra.symlink_to('Equality.form')
    run('--audit', host='./out/form3', ok=False)
    extra.unlink()
    extra.write_text('theorem broken : forall (P : Prop), P by term Prop')
    run('--audit', host='./out/form3', ok=False)
    extra.unlink()

    # Eight 128 KiB files fill the 1 MiB closure. Keep six dense batches to
    # exercise the last action without exceeding the separate action budget.
    (kit/'Pad.form').write_text(' ' * 131072)
    (kit/'Fill.form').write_text('import Pad\n'.ljust(131072))
    for i in range(6):
        text = 'def P : Type := Prop\n' if not i else f'import F{i-1}\n'
        if i == 5:
            text += 'import Fill\nF\n'
        text += ''.join(f'def T{i}_{j} : Type := ' + 'P->'*80 + 'P\n' for j in range(350))
        (kit/f'F{i}.form').write_text(text.ljust(131072))
    report = run('--check', '--kind', 'rows', 'F5.form', '--unverified').splitlines()
    if len(report) != 2101 or report[-1] != 'checked T5_349 by term':
        raise AssertionError('truncated term batch')
    run('--kind', 'rows', 'F5.form', 'out/limit.bin', '--unverified')
    if (kit/'out/limit.bin').read_bytes() != struct.pack('<4Q', 5, 0, 0, 0):
        raise AssertionError('wrong image at full aggregate budget')
    last = kit/'F5.form'
    text = last.read_text()
    # The extra file adds exactly one source byte, without changing the
    # length of the root or putting a program in an imported file.
    (kit/'Extra.form').write_text('#')
    last.write_text(('import Extra\n' + text)[:131072])
    over = 'import closure exceeds 1048576 source bytes'
    run('--check', '--kind', 'rows', 'F5.form', '--unverified', error=over)
    run('--kind', 'rows', 'F5.form', 'out/over', '--unverified', error=over)
    if (kit/'out/over').exists():
        raise AssertionError('published an oversized import closure')
    last.write_text(text.replace('T5_349 : Type', 'T5_349 : Prop'))
    run('--check', '--kind', 'rows', 'F5.form', '--unverified', fail_at='T5_349')
    run('--kind', 'rows', 'F5.form', 'out/rejected', '--unverified', fail_at='T5_349')
    if (kit/'out/rejected').exists():
        raise AssertionError('published with an invalid final declaration')
    (kit/'input').write_bytes(b'\x01\x00')
    cert = ('--publish', 'input', 'out/checked.zip', '--spec', SPEC,
            '--certificate', 'ReleaseWitness.demoLiteral')
    run(*cert, host='./out/form3')
    checked = (kit/'out/checked.zip').read_bytes()
    run(*cert)
    if checked != (kit/'out/checked.zip').read_bytes():
        raise AssertionError('rebuilt checker disagreed about the certificate')
    args = ('--check-release', 'input', '--spec', SPEC, '--evidence', 'out/proof.zip')
    run(*args)
    archive = kit/'out/proof.zip'
    prior = archive.read_bytes()
    with ZipFile(archive) as z:
        manifest = json.loads(z.read('manifest.json'))
        if (manifest['format'] != 'formlang-check-evidence-v2' or z.read('artifact.bin') != b'\x01\x00'
                or manifest['spec'] != SPEC or f'--spec {SPEC}' not in manifest['replay']
                or manifest['checker_sha256'] != sha256((kit/'form').read_bytes()).hexdigest()):
            raise AssertionError('incorrect evidence bundle')
    (kit/'input').write_bytes(b'\x02\x00')
    run(*args, ok=False)
    run(*cert, ok=False)
    if checked != (kit/'out/checked.zip').read_bytes():
        raise AssertionError('rejected artifact replaced native certificate')
    if archive.read_bytes() != prior:
        raise AssertionError('failed admission replaced prior output')
    (kit/'bootstrap/form.sha256').write_bytes(b'0'*64 + b'  form\n')
    run('--bootstrap', 'bad', ok=False)
    if (kit/'bad').exists():
        raise AssertionError('published after a failed pin')
    print(f'PASS: cold start, empty PATH, bare requests, witness-free bootstrap, three identical hosts, '
          f'RV64 and ISA fixed points, {len(roots)} proof roots, native certificate and replay evidence')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        check(Path(tmp).resolve())
