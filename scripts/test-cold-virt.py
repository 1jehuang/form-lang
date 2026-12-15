#!/usr/bin/env python3
"""External transport and byte oracle for the bare cold build (docs/FORM-BARE.md)."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
RESULT = 0x80010000
HOST_RAM = 0x8f000000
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


def pack(files):
    blob = b''.join(name.encode('ascii') + b'\0' + data + b'\0'
                    for name, data in files.items()) + b'\0'
    if len(blob) > 1048576:
        raise ValueError('archive exceeds 1 MiB')
    return blob


def exported(files):
    # Give the exporter only the same texts. No executable goes into guest RAM.
    with tempfile.TemporaryDirectory() as tmp:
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


def boot(args, blob, negative=False):
    with tempfile.TemporaryDirectory() as tmp:
        ram = Path(tmp)
        (ram / 'monitor').write_bytes(bytes.fromhex((ROOT / 'bootstrap/zero/virt.hex').read_text()))
        (ram / 'archive').write_bytes(blob)
        cmd = [args.qemu, '-machine', 'virt', '-accel', 'tcg', '-smp', '1', '-m', '512M',
               '-bios', 'none', '-nodefaults', '-display', 'none', '-nic', 'none',
               '-device', 'loader,file=monitor,addr=0x80000000,force-raw=on',
               '-device', 'loader,file=archive,addr=0x81000000,force-raw=on',
               '-qmp', 'stdio']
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('archive', nargs='?', type=Path, help='use an existing export instead of running ./form')
    mode.add_argument('--source-only', action='store_true', help='pack checkout directly without running ./form')
    parser.add_argument('--reference', type=Path, help='byte oracle (default: form unless saving outputs)')
    parser.add_argument('--output', type=Path, help='save raw stopped bytes to a new file')
    parser.add_argument('--native-output', type=Path, help='save checked native ELF to a new file')
    parser.add_argument('--qemu', default=shutil.which('qemu-system-riscv64') or
                        str(Path.home() / '.local/qemu-rv/usr/bin/qemu-system-riscv64'))
    parser.add_argument('--timeout', type=int, default=300, help='seconds per boot')
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    files = sources()
    if args.archive:
        blob = args.archive.read_bytes()
    elif args.source_only:
        blob = pack(files)
    else:
        blob = exported(files)
    if blob != pack(files):
        raise ValueError('archive differs from current source texts or framing')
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
        for label, changed in [
            ('missing birth', {k: v for k, v in files.items() if k != BIRTH}),
            ('trailing seed separator', files | {SEED: files[SEED] + b'\n'}),
            ('non-ASCII resource', files | {HOST: b'\xff' + files[HOST]}),
            ('changed assembler', files | {'bootstrap/registers.form': files['bootstrap/registers.form'] + b'\n[1] = 2\n'}),
            ('empty emitter', files | {'bootstrap/linux.form': b''}),
        ]:
            boot(args, pack(changed), negative=True)
            print(f'rejected: {label}', flush=True)
    if args.output:
        with args.output.open('xb') as dest:
            dest.write(output)
    if args.native_output:
        with args.native_output.open('xb') as dest:
            dest.write(native)


if __name__ == '__main__':
    main()
