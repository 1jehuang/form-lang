#!/usr/bin/env python3
"""Build the actual BIOS release ELF, then kernel-check the linked retry CFG.

Run after lake build FormLang.Sys.TsoLinked. Requires a sibling rust-kernel
(or FRAMEKERNEL), cached Cargo deps, stable x86_64-unknown-none and GNU
binutils. Trust Cargo/rustc, symbol and DWARF provenance and byte extraction,
not a source-to-code proof. No writing to the sibling's target directory.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
KERNEL = Path(os.environ.get('FRAMEKERNEL', ROOT.parent / 'rust-kernel')).resolve()
TARGET = 'x86_64-unknown-none'
BUILD = ROOT / '.lake' / 'retry'
LOCK = '<hal::spinlock::SpinLock<kernel::linux_abi::PipeBuf>>::lock'
HOOK = 'hal::tlb::service_pending'


def output(*args):
    return subprocess.check_output(args, text=True)


def build():
    # scripts/build-bios-img.sh RELEASE=1, before GRUB packaging.
    env = os.environ.copy()
    env.pop('CARGO_ENCODED_RUSTFLAGS', None)
    env['RUSTFLAGS'] = ('-C relocation-model=pic '
                        f'-C link-arg=-T{KERNEL}/crates/boot-bios/linker.ld '
                        '-C link-arg=--pie -C link-arg=--apply-dynamic-relocs '
                        '-C link-arg=--no-dynamic-linker')
    print(output('rustup', 'run', 'stable', 'rustc', '--version').strip(), flush=True)
    run = subprocess.run(['rustup', 'run', 'stable', 'cargo', 'build',
                          '--manifest-path', KERNEL / 'Cargo.toml', '--target-dir', BUILD,
                          '--locked', '--offline', '--release', '-p', 'boot-bios',
                          '--target', TARGET], env=env, stderr=subprocess.PIPE, text=True)
    if run.returncode:
        raise SystemExit(run.stderr)
    return BUILD / TARGET / 'release' / 'boot-bios'


def extract(elf):
    symbols = output('nm', '-SC', elf).splitlines()

    def symbol(name):
        [(addr, size)] = [(int(a, 16), int(n, 16)) for line in symbols
                          if len(fields := line.split(None, 3)) == 4
                          for a, n, kind, label in [fields]
                          if label == name and kind in ('t', 'T')]
        return addr, size

    base, size = symbol(LOCK)
    hook, _ = symbol(HOOK)
    if size < 90:
        raise SystemExit('short lock symbol')
    dump = output('objdump', '-dw', f'--start-address={base}',
                  f'--stop-address={base + 90}', elf)
    raw = bytearray()
    for line in dump.splitlines():
        m = re.match(r'^\s*([0-9a-f]+):\t([0-9a-f ]+)\t', line)
        if m:
            if int(m[1], 16) != base + len(raw):
                raise SystemExit('noncontiguous lock disassembly')
            raw.extend(bytes.fromhex(m[2]))
    if len(raw) != 90:
        raise SystemExit('incomplete lock disassembly:\n' + dump)
    # Confirm both CAS instructions, pause and the periodic hook came from
    # the intended lines of the real generic implementation (including inlining).
    source = (KERNEL / 'crates/hal/src/spinlock.rs').read_text().splitlines()
    for offset, needle in [(14, '.compare_exchange_weak('), (66, '.compare_exchange_weak('),
                           (74, 'spin_loop();'), (83, 'contended_spin();')]:
        lines = output('addr2line', '-i', '-e', elf, hex(base + offset))
        nums = re.findall(r'/crates/hal/src/spinlock.rs:(\d+)', lines)
        if not any(source[int(n) - 1].strip() == needle for n in nums):
            raise SystemExit(f'wrong provenance for {needle} at +{offset}: {lines}')
    return base, hook, raw


def check(base, hook, raw):
    # All verdicts are Lean reductions on the exact bytes, not Python matches.
    script = f'''import FormLang.Sys.TsoLinked
open FormLang.Sys.Tso.Retry
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def image : Bytes := {list(raw)}
theorem linked : accept {base} {hook} image = true := by decide +kernel
#check FormLang.Sys.Tso.Linked.certificate linked
#check FormLang.Sys.Tso.Linked.observed linked
#check retry_safe linked
#check retry_observed linked
#check service_cadence linked
'''
    mutants = {11: 0, 14: 0x90, 20: 0x74, 59: 0, 64: 0x89, 66: 0x90,
               71: 81, 72: 0x75, 73: 0xcb, 74: 0x90, 77: 0xcd, 82: 0xee,
               84: raw[84] ^ 1, 89: 0xe7}
    for offset, value in mutants.items():
        script += (f'example : accept {base} {hook} (image.set {offset} {value}) = false '
                   ':= by decide +kernel\n')
    subprocess.run(['lake', 'env', 'lean', '--stdin'], input=script, text=True, check=True)
    print(f'{LOCK} at {base:#x}, hook {hook:#x}, prefix sha256={hashlib.sha256(raw).hexdigest()}, '
          f'{len(mutants)} mutants rejected')


if __name__ == '__main__':
    os.chdir(ROOT)
    check(*extract(build()))
