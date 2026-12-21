#!/usr/bin/env python3
"""Check the lifted bucket loops (FormLang/TsoBucketCode.form, TsoBucketSem.form)
against a full HAL object, end to end in Form.

Run from anywhere: scripts/check-tso-bucket.py [path/to/rust-kernel]
Requires GNU binutils, stable rustc with x86_64-unknown-none and cached
Cargo dependencies (the same release build as check-tso-retry.py).
Snapshot: rust-kernel 5f8feb9a638e, rustc 1.99.1 (58cf8f9c3). No stub
modules. Checks standalone methods and the BIOS inlined pay_debt loops.
"""
import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'x86_64-unknown-none'


def lit(n):
    """Binary N literal, LSB outermost, as FormLang/BinNat spells it."""
    s = 'nz'
    for b in (bin(n)[2:] if n else ''):
        s = f'(n{b} {s})'
    return s


def bl(data):
    s = 'blnil'
    for b in reversed(bytes(data)):
        s = f'(blcons {lit(b)} {s})'
    return s


def form_decide(claims, mutate=None, extra=(), target='TsoBucketCode.form'):
    """Decide each (name, Bit expr, expected) in Form against
    FormLang/TsoBucketCode.form and TsoBucketSem.form, in a scratch copy of
    FormLang. `mutate` edits `target` text first; `extra` are further
    declarations. Returns the `form --check` result."""
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as t:
        root = Path(t)
        shutil.copytree(ROOT / 'FormLang', root / 'FormLang',
                        ignore=shutil.ignore_patterns('*.olean', '.lake'))
        shutil.copy(ROOT / 'form', root / 'form')
        if mutate:
            code = root / 'FormLang' / target
            code.write_text(mutate(code.read_text()))
        lines = ['import TsoBucketSem', '']
        for name, expr, want in claims:
            lines.append(f'theorem {name} : Holds ({expr if want else f"tbNot ({expr})"}) := decide')
        lines += list(extra)
        (root / 'FormLang/TsoBucketGate.form').write_text('\n'.join(lines) + '\n')
        return subprocess.run(['./form', '--check', 'FormLang/TsoBucketGate.form'], cwd=root,
                              capture_output=True, text=True)


def drop_lock(text):
    """DATA mutant: the advance block loses its claim LOCK prefix (f0 -> 90)."""
    i = text.index('def tb_advance : BL := ')
    old = f'(blcons {lit(0xf0)} '
    j = text.index(old, i)
    if j > text.index('\n', i):
        raise SystemExit('tb_advance has no LOCK byte')
    return text[:j] + f'(blcons {lit(0x90)} ' + text[j + len(old):]


def debit_no_grant(text):
    """DATA mutant: a successful token CAS no longer reports its grant."""
    old = '(mkOut (locked m one ax (natSub ax one)) jDone one)'
    i = text.index('def tbSubtract')
    j = text.find(old, i)
    if j < 0 or j > text.index('\n\n', i):
        raise SystemExit('tbSubtract grant site changed')
    return text[:j] + old.replace('jDone one', 'jDone zero') + text[j + len(old):]


def compile_hal(src, obj):
    subprocess.run(['rustc', '--crate-name', 'hal', '--edition=2024', '-O',
                    '-Awarnings', '-Cpanic=abort', '-Ccodegen-units=1',
                    '--target', TARGET, '--crate-type', 'lib', '--emit=obj',
                    '-o', obj, src / 'lib.rs'], check=True)


def method(obj, name, expected_relocs=None):
    def dump(*flags):
        return subprocess.check_output(['objdump', *flags, obj], text=True,
                                       env=dict(os.environ, LC_ALL='C'))

    # Read the entire text section, including padding and branch displacements.
    headers = dump('-h')
    matches = re.findall(r'^\s*\d+\s+(\.text\.\S+10ipi_bucket\S+6Bucket' + name +
                         r')\s+([0-9a-f]+)\s+\S+\s+\S+\s+([0-9a-f]+)\s', headers, re.M)
    if len(matches) != 1:
        raise SystemExit(f'{name}: expected one HAL method section, got {matches}')
    section, size, offset = matches[0]
    if expected_relocs is not None:
        # Only unreachable period-zero panic setup and panic call may relocate.
        records = dump('-r', '-j', section)
        relocs = [(int(addr, 16), kind) for addr, kind in
                  re.findall(r'^([0-9a-f]+)\s+(\S+)', records, re.M)]
        if relocs != expected_relocs:
            raise SystemExit(f'{name}: unexpected relocation table: {records}')
    with obj.open('rb') as f:
        f.seek(int(offset, 16))
        data = f.read(int(size, 16))
    if len(data) != int(size, 16):
        raise SystemExit(f'{name}: truncated section')
    return data


def linked(kernel):
    os.environ['FRAMEKERNEL'] = str(kernel)
    retry = runpy.run_path(str(ROOT / 'scripts/check-tso-retry.py'))
    elf = retry['build']()
    output = retry['output']
    symbols = output('nm', '-SC', elf).splitlines()

    def symbol(name):
        [(addr, size)] = [(int(a, 16), int(n, 16)) for line in symbols
                          if len(fields := line.split(None, 3)) == 4
                          for a, n, _, label in [fields] if label == 'hal::ipi_quota::' + name]
        return addr, size

    base, size = symbol('pay_debt')
    bucket, width = symbol('BUCKET')
    if width != 32 or size < 0x1a8:
        raise SystemExit('unexpected BIOS symbol size')
    start = base + 0xcf
    dump = output('objdump', '-wd', f'--start-address={start}',
                  f'--stop-address={base + 0x1a8}', elf)
    raw = bytearray()
    for pc, data in re.findall(r'^\s*([0-9a-f]+):\t([0-9a-f ]+)\t', dump, re.M):
        if int(pc, 16) != start + len(raw):
            raise SystemExit('noncontiguous pay_debt disassembly')
        raw.extend(bytes.fromhex(data))
    if len(raw) != 0x1a8 - 0xcf:
        raise SystemExit('truncated pay_debt disassembly')
    # Form decides the image and the 5 mutants, and links the certificate.
    claims = [('bios_accepted', f'tbAccept {lit(base)} {lit(bucket)} {bl(raw)}', True)]
    for off in [0x115, 0x11a, 0x122, 0x183, 0x1a7]:
        i = off - 0xcf
        bad = raw[:i] + bytes([raw[i] ^ 1]) + raw[i+1:]
        claims.append((f'bios_mut_{off:x}', f'tbAccept {lit(base)} {lit(bucket)} {bl(bad)}', False))
    cert = [f'theorem bios_cert : CertFor {bl(raw)} :=',
            f'  certificate_for {lit(base)} {lit(bucket)} {bl(raw)} bios_accepted']
    print(f'BIOS pay_debt +0xcf..+0x1a8 at {start:#x}, BUCKET at {bucket:#x}', flush=True)
    return claims, cert


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', nargs='?', type=Path,
                        default=os.getenv('FRAMEKERNEL', ROOT.parent / 'rust-kernel'))
    src = parser.parse_args().kernel.resolve() / 'crates/hal/src'
    if not (src / 'ipi_bucket.rs').is_file():
        raise SystemExit(f'expected kernel sources in {src}')
    subprocess.run(['rustc', '-Vv'], check=True)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        obj = Path(tmp) / 'hal.o'
        compile_hal(src, obj)
        refill = method(obj, '9refill_at', [(0x1e, 'R_X86_64_PC32'), (0x24, 'R_X86_64_GOTPCREL')])
        take = method(obj, '8try_take', [])

        # Reintroduce loss of a contested claim in an isolated source copy.
        mutant = Path(tmp) / 'src'
        shutil.copytree(src, mutant)
        path = mutant / 'ipi_bucket.rs'
        text = path.read_text()
        retry = 'Err(v) => l = v,'
        if text.count(retry) != 1:
            raise SystemExit('claim loser mutation site changed')
        path.write_text(text.replace(retry, 'Err(_) => return,'))
        compile_hal(mutant, obj)
        give_up = method(obj, '9refill_at')

    # Form decides equality for both bodies, inequality for all mutants.
    claims = [('refill_eq', f'bleq tb_refill {bl(refill)}', True),
              ('take_eq', f'bleq tb_take {bl(take)}', True),
              ('rust_lost_retry', f'bleq tb_refill {bl(give_up)}', False)]
    for name, body, data, pc, old, new in [
            ('mut_lock', 'tb_refill', refill, 0x45, 0xf0, 0x90),  # remove claim LOCK
            ('mut_loser', 'tb_refill', refill, 0x4e, 0x74, 0x75),  # credit the loser
            ('mut_repeat', 'tb_refill', refill, 0x9f, 0x75, 0x74),  # repeat successful credit
            ('mut_stale', 'tb_take', take, 0x24, 0x75, 0x74)]:    # report stale success
        if data[pc:pc+1] != bytes([old]):
            raise SystemExit(f'{body}: opcode drift at {pc:#x}')
        bad = data[:pc] + bytes([new]) + data[pc+1:]
        claims.append((name, f'bleq {body} {bl(bad)}', False))
    bios, cert = linked(src.parents[2])
    claims += bios
    r = form_decide(claims, extra=cert)
    if r.returncode or any(f'checked {n} by term' not in r.stdout
                           for n in [c[0] for c in claims] + ['bios_cert', 'certificate']):
        raise SystemExit('Form bucket checks failed: ' + (r.stdout + r.stderr)[-400:])
    # DATA mutant in the Form encoding table itself.
    r = form_decide(claims[:1], drop_lock)
    if r.returncode == 0 or 'refill_eq' not in r.stdout + r.stderr:
        raise SystemExit('Form DATA mutant (tb_advance LOCK dropped) not rejected at refill_eq')
    print('rejected: Form DATA mutant tb_advance LOCK->NOP at refill_eq')
    # DATA mutant in the lifted semantics: the replay chain must reject it.
    r = form_decide([], debit_no_grant, target='TsoBucketSem.form')
    if r.returncode == 0 or 'declaration one_debit failed' not in r.stdout + r.stderr:
        raise SystemExit('Form DATA mutant (debit grant dropped) not rejected at one_debit: '
                         + (r.stdout + r.stderr)[-300:])
    print('rejected: Form DATA mutant tbSubtract grant 1->0 at one_debit')
    print(f'{TARGET}: HAL refill_at {len(refill)} B, try_take {len(take)} B matched in Form; '
          'lost-retry Rust mutant and 4 object mutants rejected, BIOS accepted and 5 mutants '
          'rejected, certificate linked over the BIOS bytes, all in Form')


if __name__ == '__main__':
    main()
