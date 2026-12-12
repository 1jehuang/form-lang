#!/usr/bin/env python3
"""Strict rustc assembly snapshots for the exchange profile in Sys/TsoRust.lean."""
import re
import subprocess

TARGET = 'x86_64-unknown-linux-gnu'
LOADS = ('Relaxed', 'Acquire', 'SeqCst')
RMW = (*LOADS, 'Release', 'AcqRel')
ARGS = 'a: &AtomicU64, v: u64'
MOV = 'movq %rsi, %rax'
STORE = 'movq %rsi, (%rdi)'
XCHG = 'xchgq %rsi, (%rdi)'
CAS = 'lock cmpxchgq %rdx, (%rdi)'
BARRIERS = (['mfence'], ['lock orl $0, -64(%rsp)'])


def probes():
    for o in LOADS:
        yield 'a: &AtomicU64', 'u64', f'a.load({o})', [['movq (%rdi), %rax']]
    for o in ('Relaxed', 'Release', 'SeqCst'):
        yield ARGS, '()', f'a.store(v, {o})', [[XCHG if o == 'SeqCst' else STORE]]
    for o in RMW:
        if o != 'Relaxed':
            yield '', '()', f'fence({o})', BARRIERS if o == 'SeqCst' else [[]]
        yield ARGS, 'u64', f'a.swap(v, {o})', [[MOV, 'xchgq %rax, (%rdi)']]
        yield ARGS, 'u64', f'a.fetch_add(v, {o})', [[MOV, 'lock xaddq %rax, (%rdi)']]
        for failure in LOADS:
            for op in ('compare_exchange', 'compare_exchange_weak'):
                expr = f'a.{op}(v, n, {o}, {failure}).unwrap_or_else(|x| x)'
                yield ARGS + ', n: u64', 'u64', expr, [[MOV, CAS]]
    for o in ('AcqRel', 'SeqCst'):
        expr = f'a.store(v, Release); fence({o}); b.load(Acquire)'
        barriers = BARRIERS if o == 'SeqCst' else [[]]
        yield ARGS + ', b: &AtomicU64', 'u64', expr, [
            [STORE, *barrier, 'movq (%rdx), %rax'] for barrier in barriers]


def instructions(asm):
    body = re.search(r'^probe:\n(.*?)^\.Lfunc_end\d+:', asm, re.M | re.S)
    if not body:
        raise ValueError('missing probe body')
    lines = [' '.join(line.split('#')[0].split()) for line in body[1].splitlines()]
    return [line for line in lines if line and not line.startswith('.cfi_')]


def matches(asm, expected):
    actual = instructions(asm)
    return any(actual == code + ['retq'] for code in expected)


def main():
    subprocess.run(['rustc', '-vV'], check=True)
    for mutant, expected in [(STORE, [[XCHG]]), (MOV + '\ncmpxchgq %rdx, (%rdi)', [[MOV, CAS]]),
                             ('', BARRIERS)]:
        if matches(f'probe:\n{mutant}\nretq\n.Lfunc_end0:', expected):
            raise SystemExit('accepted mutant: ' + mutant)
    # Separate compilations avoid merging identical functions into aliases.
    for count, (args, result, expr, expected) in enumerate(probes(), 1):
        source = f'''#![no_std]
use core::sync::atomic::*;
use core::sync::atomic::Ordering::*;
#[no_mangle] pub fn probe({args}) -> {result} {{ {expr} }}'''
        asm = subprocess.check_output([
            'rustc', '--edition=2021', '--crate-type=lib', '--target', TARGET,
            '-O', '--emit=asm', '-o', '-', '-'], input=source, text=True)
        if not matches(asm, expected):
            raise SystemExit(f'{expr}: expected {expected} + retq, got {instructions(asm)}')
        if expr == 'fence(SeqCst)':
            print('SC fence:', instructions(asm)[0])
    print(f'{TARGET}: {count} probes passed, 3 assembly mutants rejected')


if __name__ == '__main__':
    main()
