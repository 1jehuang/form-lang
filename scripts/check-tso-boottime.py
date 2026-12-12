#!/usr/bin/env python3
"""Compile the real HAL module in isolation. Pass the rust-kernel root as argv[1].

This is a source and rustc snapshot for the two contended tso-herd probes,
not a kernel build. Stub out frequency calibration and serial output, and
use the x86_64 intrinsic as the timestamp source. No kernel code is run.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess


def check_asm(asm):
    for op, symbol in [('cmpxchgq', 'HANDOFF'), ('xaddq', 'NMARKS')]:
        pattern = rf'^\s*lock\s+{op}\s+%\w+,\s*\w*boottime\d+{symbol}\w*\(%rip\)$'
        if len(re.findall(pattern, asm, re.M)) != 1:
            raise ValueError(f'expected one lock {op} on {symbol}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', type=Path, nargs='?',
                        default=Path(__file__).resolve().parents[2] / 'rust-kernel')
    path = parser.parse_args().kernel.resolve() / 'crates/hal/src/boottime.rs'
    src = ' '.join(path.read_text().split())
    for site in ['static HANDOFF: AtomicU64 = AtomicU64::new(0);',
                 'static NMARKS: AtomicUsize = AtomicUsize::new(0);',
                 'HANDOFF.compare_exchange(0, crate::rng::rdtsc(), Ordering::AcqRel, Ordering::Acquire)',
                 'let i = NMARKS.fetch_add(1, Ordering::AcqRel);']:
        if src.count(site) != 1:
            raise ValueError(f'{path}: source drift: {site}')
    harness = '''#![no_std]
#[macro_export] macro_rules! kprintln {
    ($($arg:tt)*) => { core::hint::black_box(format_args!($($arg)*)) };
}
mod rng {
    pub fn rdtsc() -> u64 { unsafe { core::arch::x86_64::_rdtsc() } }
    pub fn tsc_hz() -> (u64,) { (1,) }
}
''' + f'#[path={json.dumps(str(path), ensure_ascii=False)}] pub mod boottime;'
    asm = subprocess.check_output(['rustc', '--edition=2021', '--target=x86_64-unknown-linux-gnu',
                                   '--crate-type=lib', '-O', '--emit=asm', '-o', '-', '-'],
                                  input=harness, text=True)
    check_asm(asm)
    for op in ('cmpxchgq', 'xaddq'):
        try:
            check_asm(re.sub(rf'\block\s+{op}', op, asm))
        except ValueError:
            print(f'Control rejected: missing lock on {op}')
        else:
            raise AssertionError(f'{op} lock deletion survived')
    print(f'{path}: HANDOFF lock cmpxchgq and NMARKS lock xaddq agree')


if __name__ == '__main__':
    main()
