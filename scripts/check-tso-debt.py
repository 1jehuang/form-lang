#!/usr/bin/env python3
"""Checks FormLang/TsoDebt.form with ./form plus a mutant; the Rust oracle is the Form
trie twin (TsoDebtOracle.form, certified per event, no lake). Optional trusted rust-kernel root.

Compile actual production modules (not cfg(test)) and compare against Form
chargeOn/round at each public call boundary. Host stubs only for the platform:
slot, TSC, service_pending and unused sync cost hooks. No kernel tree writes.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def form_gate(root, old, new, decl):
    """./form --check FormLang/{root}.form, then a copy-based mutant that must fail at decl."""
    subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=ROOT, check=True,
                   stdout=subprocess.DEVNULL)
    src = (ROOT / f'FormLang/{root}.form').read_text()
    if src.count(old) != 1:
        raise SystemExit(f'{root} mutant anchor drift: {old}')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        shutil.copy2(ROOT / 'form', work / 'form')
        (work / f'FormLang/{root}.form').write_text(src.replace(old, new))
        r = subprocess.run(['./form', '--check', f'FormLang/{root}.form'], cwd=work,
                           capture_output=True, text=True)
        if r.returncode == 0 or f'declaration {decl} failed type checking' not in r.stdout + r.stderr:
            raise SystemExit(f'{root} mutant not rejected at {decl}: {(r.stdout + r.stderr)[-500:]}')
    print(f'{root}.form checked; mutant rejected at {decl}')

RUST = r'''
mod sync;
mod ipi_charge;
mod ipi_bucket;
mod ipi_quota;
mod cost {
    pub enum Cost { LockAcquire, LockSpin }
    pub fn add(_: Cost, _: u64) { unreachable!() }
}
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
static CPU: AtomicUsize = AtomicUsize::new(0);
static CLOCK: AtomicU64 = AtomicU64::new(0);
static READS: AtomicU64 = AtomicU64::new(0);
static WAITS: AtomicU64 = AtomicU64::new(0);
mod rng {
    use super::*;
    pub fn rdtsc() -> u64 {
        assert!(READS.fetch_add(1, Relaxed) < 500);
        CLOCK.load(Relaxed)
    }
}
mod tlb {
    use super::*;
    pub const MAX_CPUS: usize = 256;
    pub fn cpu_slot() -> usize { CPU.load(Relaxed) }
    pub fn service_pending() {
        WAITS.fetch_add(1, Relaxed);
        CLOCK.fetch_add(3, Relaxed);
    }
}
fn main() {
    for cap in 1..=4 {
        for start in 0..=cap {
            for period in [1, 7, 19] {
                ipi_quota::probe(start, cap, period);
            }
        }
    }
}
'''

PROBE = r'''
pub fn probe(start: u64, cap: u64, period: u64) {
    use crate::{CPU, CLOCK, READS, WAITS};
    use Ordering::Relaxed;
    for word in DEBT.iter().chain([&CHARGED, &THROTTLED, &READS, &WAITS, &CLOCK]) {
        word.store(0, Relaxed);
    }
    BUCKET.set(start, cap, period, 0);
    for (i, cpu) in [0, 1, 1, 2, 0, 256, 1, 2, 3, 0, 255, 1, 2].into_iter().enumerate() {
        CPU.store(cpu, Relaxed);
        if i == 10 { CLOCK.fetch_add(57, Relaxed); }
        if i < 8 { charge(); } else { pay_debt(); }
        let (c, t) = ipi_stats();
        let d = |i: usize| DEBT[i].load(Relaxed);
        let sum: u64 = DEBT.iter().map(|x| x.load(Relaxed)).sum();
        println!("{} {} {} {} {} {} {} {} {} {} {} {}", BUCKET.probe_last(), BUCKET.tokens(),
            c, t, d(0), d(1), d(2), d(255), sum, CLOCK.load(Relaxed), READS.load(Relaxed), WAITS.load(Relaxed));
    }
}
'''

def form_oracle():
    """Expected rows, certified by ./form against the real TsoDebt (see tsodebt_cert)."""
    import sys, time
    sys.path.insert(0, str(ROOT / 'scripts'))
    import tsodebt_cert as tc
    t0 = time.time()
    form_gate('TsoDebtOracle', '(fun (u : DSt) => mkD m2 (dadd (dC u) b3) (dadd (dR u) tbOne) (dadd (dW u) tbOne) x2)',
              '(fun (u : DSt) => mkD m2 (dadd (dC u) b3) (dadd (dR u) tbOne) (dW u) x2)', 'dsr_work')
    t1 = time.time()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp)
        shutil.copytree(ROOT / 'FormLang', work / 'FormLang', ignore=shutil.ignore_patterns('*.lean', '*.olean'))
        shutil.copy2(ROOT / 'form', work / 'form')
        names = []
        for i in range(0, len(tc.KEYS), 4):
            name = f'TsoDebtCert{i // 4}'
            (work / f'FormLang/{name}.form').write_text(tc.module(tc.KEYS[i:i + 4]))
            names.append(name)
        procs = [subprocess.Popen(['./form', '--check', f'FormLang/{n}.form'], cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) for n in names]
        for n, pr in zip(names, procs):
            out = pr.communicate()[0]
            want = [f'checked t{c}_{s}_{p} by term' for c, s, p in tc.KEYS[names.index(n) * 4:names.index(n) * 4 + 4]]
            if pr.returncode != 0 or any(w not in out for w in want):
                raise SystemExit(f'{n}: certificate rejected: {out[-500:]}')
        # A wrong hint must be refused: bump one certified total.
        rows, _ = tc.replay(1, 0, 19)
        src = tc.module([(1, 0, 19)])
        bad = src.replace(f'(dbleq ', '(dbleq ', 1)
        k = src.index('theorem r1_0_19')
        lit = src[k:].split(') := decide')[0]
        flat = [x for r in rows for x in r]; flat2 = flat[:]; flat2[8] += 1
        bad = src.replace(lit, lit.replace(tc.bl(flat), tc.bl(flat2)))
        (work / 'FormLang/TsoDebtCertBad.form').write_text(bad)
        r = subprocess.run(['./form', '--check', 'FormLang/TsoDebtCertBad.form'], cwd=work, capture_output=True, text=True)
        if r.returncode == 0 or 'declaration r1_0_19 failed' not in r.stdout + r.stderr:
            raise SystemExit(f'wrong row hint not rejected: {(r.stdout + r.stderr)[-300:]}')
    t2 = time.time()
    print(f'TsoDebt Form oracle: {len(tc.KEYS)} traces certified; oracle {t1 - t0:.1f}s, certificates {t2 - t1:.1f}s; bad hint rejected at r1_0_19')
    return [' '.join(map(str, row)) for c, s, p in tc.KEYS for row in tc.replay(c, s, p)[0]]


def check_sites(kernel):
    # Fail closed on drift at production boundaries. Lexical, not a Rust parser.
    for filename, expected in [
        ('hal/src/tlb.rs', 'if self.user_only || self.root != 0 { crate::ipi_quota::charge(); } crate::lapic::send_ipi('),
        ('hal/src/tlb.rs', 'pub const MAX_CPUS: usize = 256;'),
        ('hal/src/percpu.rs', 'if cpu < online() { crate::ipi_quota::charge(); crate::tlb::send_vector(cpu, RESCHED_VECTOR);'),
        ('kernel/src/linux_abi.rs', 'hal::ipi_quota::pay_debt();'),
        ('kernel/src/linux_abi/tasks.rs', 'hal::ipi_quota::pay_debt();'),
    ]:
        text = (kernel / 'crates' / filename).read_text()
        if ' '.join(re.sub(r'//.*', '', text).split()).count(expected) != 1:
            raise SystemExit(f'{filename}: expected one {expected}')


def check(kernel, work):
    form_gate('TsoDebt', '  pick Heap (beq (m one) zero) (bump (bump (bump m two) three) (add four (slot cpu)))', '  pick Heap (beq (m one) zero) (bump (bump m two) (add four (slot cpu)))', 'charge_replay')
    check_sites(kernel)
    src = kernel / 'crates/hal/src'
    for name in ('sync.rs', 'ipi_charge.rs', 'ipi_bucket.rs'):
        (work / name).write_bytes((src / name).read_bytes())
    with (work / 'ipi_bucket.rs').open('a') as f:
        f.write('\nimpl Bucket { pub fn probe_last(&self) -> u64 { self.last.load(Ordering::Relaxed) } }\n')
    (work / 'main.rs').write_text(RUST)
    expected = form_oracle()
    if len(expected) != 546:
        raise SystemExit(f'bad oracle row count: {len(expected)}')
    quota = (src / 'ipi_quota.rs').read_text()

    def run(source):
        (work / 'ipi_quota.rs').write_text(source + PROBE)
        subprocess.run(['rustc', '--edition=2024', '-O', '-Awarnings', 'main.rs', '-o', 'probe'],
                       cwd=work, check=True)
        return subprocess.check_output([work / 'probe'], timeout=10, text=True).splitlines()

    actual = run(quota)
    for i, (a, b) in enumerate(zip(expected, actual, strict=True)):
        if a != b:
            raise SystemExit(f'boundary {i}: Form {a}, Rust {b}')
    mutants = [
        ('THROTTLED.fetch_add(1,', 'THROTTLED.fetch_add(2,'),
        ('DEBT[cpu.min(MAX_CPUS - 1)].fetch_add(1,', 'DEBT[cpu.min(MAX_CPUS - 1)].fetch_add(2,'),
        ('let d = &DEBT[cpu.min(MAX_CPUS - 1)];', 'let d = &DEBT[0];'),
        ('d.fetch_sub(1, Ordering::AcqRel);', 'd.store(0, Ordering::Release);'),
    ]
    for old, new in mutants:
        if quota.count(old) != 1 or run(quota.replace(old, new)) == expected:
            raise SystemExit(f'undetected or missing mutation: {old}')
    print(f'IPI debt: {len(actual)} Rust/Form snapshots match, {len(mutants)} mutants rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', nargs='?', type=Path, default=ROOT.parent / 'rust-kernel')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        check(parser.parse_args().kernel.resolve(), Path(tmp).resolve())
