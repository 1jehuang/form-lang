#!/usr/bin/env python3
"""Checks FormLang/TsoDebt.form with ./form plus a mutant; the Rust oracle is still the
legacy Lean probe (lake). Optional trusted rust-kernel root.

Compile actual production modules (not cfg(test)) and compare against Lean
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

LEAN = r'''
import FormLang.Sys.TsoDebt
open FormLang.Sys.Tso.Ipi.Debt

-- Force partial applications once per memory update, not once per later read.
def snapshot (m : Mem) : Array Nat := (List.range 260 |>.map m).toArray

def main : IO Unit := do
  for cap in [1:5] do
    for start in [0:cap+1] do
      for p in [1,7,19] do
        let mut m : Mem := fun j => if j = 1 then start else 0
        let mut clock := 0
        let mut reads := 0
        let mut waits := 0
        for i in [0:13], cpu in [0,1,1,2,0,256,1,2,3,0,255,1,2] do
          if i == 10 then clock := clock + 57
          if i < 8 then
            let a := snapshot (chargeOn cpu m)
            m := fun j => a[j]!
          else
            for _ in [0:500] do
              if owed cpu m == 0 then break
              reads := reads + 1
              let d := round cpu cap p clock m
              if owed cpu d == owed cpu m then
                waits := waits + 1
                clock := clock + 3
              let a := snapshot d
              m := fun j => a[j]!
            if owed cpu m != 0 then throw (IO.userError "drain timeout")
          IO.println s!"{m 0} {m 1} {m 2} {m 3} {m 4} {m 5} {m 6} {m 259} {total m 256} {clock} {reads} {waits}"
'''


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
    (work / 'Probe.lean').write_text(LEAN)
    output = subprocess.check_output(['lake', 'env', 'lean', '--run', work / 'Probe.lean'], cwd=ROOT, text=True)
    expected = output.splitlines()
    if len(expected) != 546:
        raise SystemExit(f'bad Lean output: {output[:500]}')
    quota = (src / 'ipi_quota.rs').read_text()

    def run(source):
        (work / 'ipi_quota.rs').write_text(source + PROBE)
        subprocess.run(['rustc', '--edition=2024', '-O', '-Awarnings', 'main.rs', '-o', 'probe'],
                       cwd=work, check=True)
        return subprocess.check_output([work / 'probe'], timeout=10, text=True).splitlines()

    actual = run(quota)
    for i, (a, b) in enumerate(zip(expected, actual, strict=True)):
        if a != b:
            raise SystemExit(f'boundary {i}: Lean {a}, Rust {b}')
    mutants = [
        ('THROTTLED.fetch_add(1,', 'THROTTLED.fetch_add(2,'),
        ('DEBT[cpu.min(MAX_CPUS - 1)].fetch_add(1,', 'DEBT[cpu.min(MAX_CPUS - 1)].fetch_add(2,'),
        ('let d = &DEBT[cpu.min(MAX_CPUS - 1)];', 'let d = &DEBT[0];'),
        ('d.fetch_sub(1, Ordering::AcqRel);', 'd.store(0, Ordering::Release);'),
    ]
    for old, new in mutants:
        if quota.count(old) != 1 or run(quota.replace(old, new)) == expected:
            raise SystemExit(f'undetected or missing mutation: {old}')
    print(f'IPI debt: {len(actual)} Rust/Lean snapshots match, {len(mutants)} mutants rejected')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', nargs='?', type=Path, default=ROOT.parent / 'rust-kernel')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        check(parser.parse_args().kernel.resolve(), Path(tmp).resolve())
