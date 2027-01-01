#!/usr/bin/env python3
"""External transport and byte oracle for the bare cold build (docs/FORM-BARE.md)."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
RESULT = 0x80010000
ARCHIVE = 0x81000000
REQUEST = 0x81200000
ARCHIVE_LIMIT = REQUEST - ARCHIVE
APP_BODY_LIMIT = 2097152  # excludes the separate 16-byte request header
MISSING = 994  # slot 23: no linked program proof
HOST_RAM = 0x8f000000
# Kind, output buffer (word address), width and maximum element count
# from bootstrap/compile.form. Check-only may publish no data at all.
APP = {'elf': (1, 3700000, 4, 246784), 'form': (2, 2100000, 8, 524288),
       'serialized': (3, 2800000, 8, 655360), 'check': (4, 0, 0, 0)}
NATIVE_WORDS = 10675
NATIVE_SHA256 = 'a8c632f7b0836f6eca21422a04bba9933cd98acd2027ab6b1fd52dd4dc8af1b4'
SEED = 'bootstrap/registers-seed.form'
BIRTH = 'bootstrap/zero/birth.form'
HOST = 'bootstrap/host.txt'


def sources():
    resource = Path(HOST).read_bytes()
    names = {SEED, BIRTH, HOST}
    for line in resource.decode('ascii').splitlines():
        key, _, name = line.partition(' ')
        if key.isdecimal() and 407 <= int(key) <= 463 and name:
            if not name.startswith('bootstrap/') or '..' in Path(name).parts:
                raise ValueError(f'unexpected module path: {name}')
            names.add(name)
    files = {name: Path(name).read_bytes() for name in sorted(names)}
    for name, body in files.items():
        if not body or not body.isascii() or b'\0' in body:
            raise ValueError(f'expected nonempty ASCII text: {name}')
    return files


def pack(files, limit=ARCHIVE_LIMIT):
    blob = b''.join(name.encode('ascii') + b'\0' + data + b'\0'
                    for name, data in files.items()) + b'\0'
    if len(blob) > limit:
        raise ValueError(f'archive exceeds {limit} bytes')
    return blob


def exported(files):
    # Give the exporter only the same texts. No executable goes into guest RAM.
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp)
        for name, body in files.items():
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(body)
        subprocess.run([Path('form').resolve(), '--cold-input', 'inputs'], cwd=root, check=True)
        return (root / 'inputs').read_bytes()


def read_native(save):
    count, = struct.unpack('<Q', save(HOST_RAM + 110 * 8, 8))
    if count != NATIVE_WORDS:
        raise RuntimeError(f'bad native word count: {count}')
    cells = save(HOST_RAM + 7000000 * 8, count * 8)
    words = struct.unpack(f'<{count}Q', cells)
    if any(word > 0xffffffff for word in words):
        raise RuntimeError('native word exceeds 32 bits')
    native = struct.pack(f'<{count}I', *words)
    digest = hashlib.sha256(native).hexdigest()
    if digest != NATIVE_SHA256:
        raise RuntimeError(f'native pin mismatch: {digest}')
    return native


def app_request(kind, sources):
    # Names are flat. The actual import resolver decides which files it needs.
    if 'Root.form' not in sources:
        raise ValueError('missing application root')
    for name, data in sources.items():
        if (not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]{0,249}\.form', name) or
                not 0 < len(data) <= 131072 or not data.isascii() or b'\0' in data):
            raise ValueError(f'invalid application source: {name}')
    body = pack(dict(sorted(sources.items())), APP_BODY_LIMIT)
    return struct.pack('<QQ', APP[kind][0], len(body)) + body


def unpack_request(raw):
    # Check only the transport. Never resolve imports or check Form here.
    if not 16 < len(raw) <= APP_BODY_LIMIT + 16:
        raise ValueError('invalid request length')
    tag, size = struct.unpack_from('<QQ', raw)
    kind = next((name for name, spec in APP.items() if spec[0] == tag), None)
    parts = raw[16:].split(b'\0')
    if not kind or size != len(raw) - 16 or len(parts) % 2 or parts[-2:] != [b'', b'']:
        raise ValueError('invalid request framing')
    files = {parts[i].decode('ascii'): parts[i + 1] for i in range(0, len(parts) - 2, 2)}
    if app_request(kind, files) != raw:
        raise ValueError('unsorted or duplicate request files')
    return kind, files


def read_app(save, kind, reject=None):
    report = struct.unpack('<7Q', save(RESULT, 56))
    if reject is not None:
        if report != (2, 0, 0, 0, 0, 0, reject):
            raise RuntimeError(f'expected refusal {reject} without output, got {report}')
        return
    status, addr, size, width, count, verdict, code = report
    if (status, verdict, code) != (1, 1, 0) or not 0 < count <= 131072:
        raise RuntimeError(f'application failed or invalid result: {report}')
    if kind == 'check':
        if addr or size or width:
            raise RuntimeError(f'invalid check result: {report}')
        return b'', count
    _, start, unit, limit = APP[kind]
    if (addr != HOST_RAM + start * 8 or width != unit or size % unit or
            not 0 < size <= unit * limit):
        raise RuntimeError(f'invalid application output span: {report}')
    if (kind == 'elf' and size <= 0x5000) or (kind == 'form' and size % 32):
        raise RuntimeError(f'invalid application framing: {report}')
    cells = save(addr, 8 * (size // unit))
    if len(cells) != 8 * (size // unit):
        raise RuntimeError('short stopped output')
    if unit == 8:
        return cells, count
    words = struct.unpack(f'<{size // 4}Q', cells)
    if any(word > 0xffffffff for word in words):
        raise RuntimeError('application word exceeds 32 bits')
    return struct.pack(f'<{len(words)}I', *words), count


def boot(args, blob, negative=False, *, kind=None, app=None, reject=None):
    if len(blob) > ARCHIVE_LIMIT:
        raise ValueError('tools archive overlaps the application request')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        ram = Path(tmp)
        (ram / 'monitor').write_bytes(bytes.fromhex((ROOT / 'bootstrap/zero/virt.hex').read_text()))
        (ram / 'archive').write_bytes(blob)
        cmd = [args.qemu, '-machine', 'virt', '-accel', 'tcg', '-smp', '1', '-m', '512M',
               '-bios', 'none', '-nodefaults', '-display', 'none', '-nic', 'none',
               '-device', 'loader,file=monitor,addr=0x80000000,force-raw=on',
               '-device', f'loader,file=archive,addr={ARCHIVE:#x},force-raw=on',
               '-qmp', 'stdio']
        if app is not None:
            (ram / 'application').write_bytes(app_request(kind, app))
            cmd += ['-device', f'loader,file=application,addr={REQUEST:#x},force-raw=on']
        with subprocess.Popen(cmd, cwd=ram, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              text=True) as vm:
            def request(command, **kwargs):
                print(json.dumps({'execute': command, 'arguments': kwargs}),
                      file=vm.stdin, flush=True)
                for line in vm.stdout:
                    reply = json.loads(line)
                    if 'error' in reply:
                        raise RuntimeError(reply)
                    if 'return' in reply:
                        return reply['return']
                raise RuntimeError('QEMU ended or timed out')

            def save(addr, size):
                request('pmemsave', val=addr, size=size, filename='dump')
                return (ram / 'dump').read_bytes()

            timer = threading.Timer(args.timeout, vm.kill)
            timer.start()
            try:
                if 'QMP' not in json.loads(vm.stdout.readline()):
                    raise RuntimeError('expected QMP greeting')
                request('qmp_capabilities')
                while not any(save(RESULT, 8)):
                    time.sleep(0.1)
                request('stop')
                if request('query-status')['running']:
                    raise RuntimeError('VM still running')
                if app is not None:
                    answer = read_app(save, kind, reject)
                    if answer is not None:
                        read_native(save)  # still the compiler built in this boot
                    return answer
                status, addr, size = struct.unpack('<QQQ', save(RESULT, 24))
                if negative:
                    if (status, addr, size) != (2, 0, 0):
                        raise RuntimeError(f'expected explicit failure, got {status, addr, size}')
                    return
                if status != 1 or not (HOST_RAM <= addr < addr + size <= 0x9f000000):
                    raise RuntimeError(f'bad result: {status, addr, size}')
                return save(addr, size), read_native(save)
            finally:
                timer.cancel()
                vm.kill()


def run_application(args, blob, kind):
    if args.request:
        kind, files = unpack_request(args.request.read_bytes())
    else:
        files = {'Root.form': args.application.read_bytes()}
    if kind == 'check' and (args.reference or args.output):
        raise ValueError('check requests do not produce output files')
    for module in args.include:
        if module.name in files:
            raise ValueError(f'duplicate application module {module.name}')
        files[module.name] = module.read_bytes()
    data, count = boot(args, blob, kind=kind, app=files)
    if args.reference and data != args.reference.read_bytes():
        raise RuntimeError(f'application output differs from {args.reference}')
    if args.output:
        with args.output.open('xb') as dest:
            dest.write(data)
    print(f'{kind}: {count} checked declarations, {len(data)} output bytes')
    if data:
        print(hashlib.sha256(data).hexdigest())


def archive_controls(args, files, size, expected):
    # Put birth, read on reset, at the far end of the tools region.
    pad = 'bootstrap/zero/Pad'
    filler = b'x' * (ARCHIVE_LIMIT - size - len(pad) - 2)
    padded = dict(sorted((files | {pad: filler}).items()))
    full = pack(padded)
    if len(full) != 2097152 or not full.endswith(files[BIRTH] + b'\0\0'):
        raise AssertionError('expected birth at the 2 MiB boundary')
    if boot(args, full) != expected:
        raise RuntimeError('cold build changed at the tools archive limit')
    try:
        pack(padded | {BIRTH: files[BIRTH] + b'\n'})
    except ValueError:
        pass
    else:
        raise RuntimeError('packed a tools archive one byte into the request')
    # Blank lines are harmless to birth. Without either NUL, even the first
    # zero byte of the absent application must not terminate the final body.
    boot(args, full[:-2] + b'\n\n', negative=True)
    print('accepted: 2 MiB of tools; rejected: overflow and unterminated birth', flush=True)


def app_controls(args, blob):
    # The differential oracle sees the exact same files once per fixture.
    # No host output, frame or expected count is supplied to the VM.
    mixed = Path('examples/mixed.form').read_bytes()
    image = Path('examples/image.form').read_bytes()
    simd = Path('examples/simd.form').read_bytes()
    equality = Path('FormLang/Equality.form').read_bytes()
    # Slots 47/48 and 57..62 must run the actual declaration and contract
    # passes, including lookups of the driver's reflected templates.
    helpers = b'''inductive Bit : Type1 where | zero : Bit | one : Bit
structure Pair (P Q : Prop) : Prop where left : P; right : Q
layout Packet where tag : 1; data : 8
dispatch Gate where call : 3
def Count : Type2 := forall (X : Type1), (X -> X) -> X -> X
inductive Starts : Count -> Prop where | atData : Starts Packet_data
theorem offset : Starts 8 := Starts_atData
theorem route : Gate_At Gate_K3 3 Gate_call := Gate_Here Gate_K3
'''
    # Use the maintained reset and its actual import closure, not a second
    # list of dependencies or a copy of the instruction stream.
    reset = Path('FormLang/KernelReset.form')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        request = Path(tmp) / 'reset'
        subprocess.run(['./form', '--bare-request', '--kind', 'form', reset, request],
                       env={}, check=True, stdout=subprocess.DEVNULL)
        kind, closure = unpack_request(request.read_bytes())
    if kind != 'form' or closure.pop('Root.form') != reset.read_bytes():
        raise RuntimeError('unexpected reset root or output kind')
    client = (b'import Equality\ntheorem id : forall (A : Type) (x : A), Eq A x x '
              b'by term fun (A : Type) (x : A) => refl A x\n')
    for name, kind, source, modules in [
            ('mixed proofs', 'elf', mixed, {}),
            ('linked check', 'check', mixed, {}),
            ('reflected image', 'form', image, {}),
            ('whole reset image', 'elf', reset.read_bytes(), closure),
            ('declaration helpers', 'check', helpers, {}),
            ('raw Sys', 'serialized', Path('examples/double.form').read_bytes(), {}),
            ('wrapping', 'form', b'L 26 0\ntheorem ring : out26 = 18446744073709551615 + 1 by affine\n', {}),
            ('import', 'check', client, {'Equality.form': equality})]:
        app = {'Root.form': source, **modules}
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for filename, data in app.items():
                (root / filename).write_bytes(data)
            # Use a named, non-Root entry in addition to the Linux oracle.
            (root / 'Entry.form').write_bytes(source)
            subprocess.run([Path('form').resolve(), '--bare-request', '--kind', kind,
                            'Entry.form', 'request'], cwd=root, env={}, check=True,
                           stdout=subprocess.DEVNULL)
            wire = (root / 'request').read_bytes()
            if wire != app_request(kind, app) or unpack_request(wire) != (kind, app):
                raise RuntimeError(f'bare request bytes differ: {name}')
            # The monitor checks component linkage, not hosted program admission.
            cmd = (['--check', '--kind', 'rows', 'Root.form'] if kind == 'check' else
                   ['--kind', 'rows' if kind == 'form' else kind, 'Root.form', 'out'])
            log = subprocess.check_output([Path('form').resolve(), *cmd], env={}, cwd=root)
            answer = b'' if kind == 'check' else (root / 'out').read_bytes()
            count = sum(line.startswith(b'checked ') for line in log.splitlines())
            if boot(args, blob, kind=kind, app=app) != (answer, count):
                raise RuntimeError(f'bare output or count differs: {name}')
            print(f'PASS bare {name}: {len(answer)} {kind} bytes, {count} declarations', flush=True)
    # Pack directly, so even a host-side refusal cannot mask a bare bypass.
    # Keep the derived imageWords proof but remove only the raw image link.
    lines = reset.read_bytes().splitlines(keepends=True)
    partial = [s for s in lines if not s.startswith(b'theorem reset_raw_image ')]
    if len(partial) != len(lines) - 1:
        raise AssertionError('missing unique reset witness')
    boot(args, blob, kind='form', app={'Root.form': b''.join(partial), **closure}, reject=MISSING)
    print('rejected without output: partial reset image', flush=True)
    for name, source, kind, code in [
            ('no bare registry', b'implements "form-isa/add-u64/v1"\n' + mixed, 'elf', 977),
            ('unlinked code', b'L 26 0\n', 'form', MISSING),
            ('unwritten register', b'L 26 0\ntheorem keep : out0 = in0 by affine\n', 'check', MISSING),
            ('SIMD', simd, 'elf', MISSING),
            ('register assembler', Path('bootstrap/registers.form').read_bytes(), 'elf', MISSING),
            ('self application', Path('bootstrap/native.form').read_bytes(), 'elf', MISSING),
            ('false affine', mixed.replace(b'in0 + in1', b'in0 + in0'), 'elf', 61),
            ('false logic', mixed.replace(b'keep : P -> P', b'keep : P -> Q'), 'elf', 61),
            ('false term', mixed.replace(b'P (first A x y)', b'P (first A y x)'), 'elf', 60),
            # Swapping commutative operands preserves the affine sum. Only
            # the exact reflected row should now fail.
            ('stale reflection', image.replace(b'x + y', b'y + x'), 'form', 60),
            ('wrong reflected offset', helpers.replace(b'Starts 8', b'Starts 1'), 'check', 60),
            ('missing import', client, 'check', 27),
            ('empty proof set', simd, 'check', 33)]:
        boot(args, blob, kind=kind, app={'Root.form': source}, reject=code)
        print(f'rejected without output: {name} ({code})', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('archive', nargs='?', type=Path, help='use an existing export instead of running ./form')
    mode.add_argument('--source-only', action='store_true', help='pack checkout directly without running ./form')
    application = parser.add_mutually_exclusive_group()
    application.add_argument('--request', type=Path, help='run an existing form --bare-request export')
    application.add_argument('--application', type=Path, help='cold compile a Form source instead of saving the host')
    parser.add_argument('--include', type=Path, action='append', default=[], help='sibling module to send with the application')
    parser.add_argument('--kind', choices=APP, help='application result (default: elf)')
    parser.add_argument('--reference', type=Path, help='byte oracle (default: form only for a no-output host build)')
    parser.add_argument('--output', type=Path, help='save raw stopped bytes to a new file')
    parser.add_argument('--native-output', type=Path, help='save checked native ELF to a new file')
    parser.add_argument('--qemu', default=os.getenv('QEMU') or shutil.which('qemu-system-riscv64') or
                        str(Path.home() / '.local/qemu-rv/usr/bin/qemu-system-riscv64'))
    parser.add_argument('--timeout', type=int, default=300, help='seconds per boot')
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    if args.application or args.request:
        if args.controls or args.native_output:
            parser.error('application mode cannot be combined with --controls or --native-output')
        if args.request and (args.kind or args.include):
            parser.error('a request already includes its kind and modules')
        if args.kind == 'check' and (args.reference or args.output):
            parser.error('--kind check does not produce a file')
    elif args.kind or args.include:
        parser.error('--kind and --include require --application')
    files = sources()
    if args.archive:
        blob = args.archive.read_bytes()
    elif args.source_only or args.application or args.request:
        blob = pack(files)
    else:
        blob = exported(files)
    if blob != pack(files):
        raise ValueError('archive differs from current source texts or framing')
    if args.application or args.request:
        return run_application(args, blob, args.kind or 'elf')
    output, native = boot(args, blob)
    reference = args.reference or (None if args.output or args.native_output else Path('form'))
    digest = hashlib.sha256(output).hexdigest()
    if reference and output != reference.read_bytes():
        raise RuntimeError(f'{len(output)}-byte output differs from {reference}: {digest}')
    print(f'{len(blob)} input bytes -> {len(output)} bytes: {digest}', flush=True)
    if reference:
        print(f'identical to {reference}', flush=True)
    print(f'native: {len(native)} bytes: {NATIVE_SHA256}', flush=True)
    oracle = Path('bootstrap/native.elf')
    if oracle.exists():
        if native != oracle.read_bytes():
            raise RuntimeError(f'native output differs from {oracle}')
        print(f'identical to {oracle}', flush=True)
    if args.controls:
        archive_controls(args, files, len(blob), (output, native))
        for label, changed in [
            ('missing birth', {k: v for k, v in files.items() if k != BIRTH}),
            ('trailing seed separator', files | {SEED: files[SEED] + b'\n'}),
            ('non-ASCII resource', files | {HOST: b'\xff' + files[HOST]}),
            ('changed assembler', files | {'bootstrap/registers.form': files['bootstrap/registers.form'] + b'\n[1] = 2\n'}),
            ('empty emitter', files | {'bootstrap/linux.form': b''}),
        ]:
            boot(args, pack(changed), negative=True)
            print(f'rejected: {label}', flush=True)
        if not args.source_only and not args.archive:
            # Exercise the full table without changing the semantics of the
            # literal. A duplicate must fail even at unchanged *valid* size.
            table = files[HOST]
            if not (b'\n842 ' in table and b'\n843 ' in table and len(table) <= 49999):
                raise RuntimeError('expected distinct compiler resource entries within the host limit')
            application = {'Root.form': b'L 0 1\ntheorem one : out0 = 1 by affine\n'}
            full = table.replace(b'\n843 ', b'\n843 ' + b'x' * (49999 - len(table)), 1)
            row, _ = boot(args, pack(files | {HOST: full}), kind='form', app=application)
            if row != struct.pack('<4Q', 0, 0, 1, 0):
                raise RuntimeError('literal changed at the resource table limit')
            boot(args, pack(files | {HOST: full.replace(b'\n843 ', b'\n843 x', 1)}),
                 kind='form', app=application, reject=0)
            print('accepted: 49999 resource bytes; rejected: 50000', flush=True)
            duplicate = table.replace(b'\n843 ', b'\n842 ', 1)
            boot(args, pack(files | {HOST: duplicate}), kind='form', app=application, reject=0)
            print('rejected: duplicate bare compiler resource', flush=True)
            app_controls(args, blob)
            # The bare compiler, not the Python transport, must reject
            # a payload changed after the implementation proof succeeded.
            compiler = 'bootstrap/compile.form'
            label = b'\nrv_check:\n'
            if files[compiler].count(label) != 1:
                raise AssertionError('missing unique RV64 translation check')
            changed = files | {compiler: files[compiler].replace(label, label + b'[3705120] = 0\n')}
            boot(args, pack(changed), kind='elf',
                 app={'Root.form': Path('examples/mixed.form').read_bytes()}, reject=996)
            print('rejected without output: damaged RV64 translation', flush=True)
    if args.output:
        with args.output.open('xb') as dest:
            dest.write(output)
    if args.native_output:
        with args.native_output.open('xb') as dest:
            dest.write(native)


if __name__ == '__main__':
    main()
