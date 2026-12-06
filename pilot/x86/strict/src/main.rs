use std::{hint::black_box, time::Instant};

core::arch::global_asm!(
    ".text",
    ".p2align 4",
    ".globl form_strict_sum",
    ".type form_strict_sum,@function",
    "form_strict_sum:",
    include_str!("emitted.inc"),
    ".size form_strict_sum, .-form_strict_sum"
);
extern "C" {
    fn form_strict_sum(a: u64, b: u64) -> u64;
}
#[inline(never)]
#[no_mangle]
pub extern "C" fn rust_sum(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}
type Leaf = unsafe extern "C" fn(u64, u64) -> u64;

fn check(a: u64, b: u64) {
    let want = (a as u128 + b as u128) as u64;
    assert_eq!(unsafe { form_strict_sum(a, b) }, want);
    assert_eq!(unsafe { black_box(rust_sum as Leaf)(a, b) }, want);
}
fn next(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}
#[inline(never)]
fn measure(f: Leaf, n: u64) -> f64 {
    let f = black_box(f);
    let mut acc = black_box(0u64);
    let start = Instant::now();
    for i in 0..n {
        acc = unsafe { f(acc, i) };
    }
    let elapsed = start.elapsed();
    assert_eq!(black_box(acc), n * (n - 1) / 2);
    elapsed.as_secs_f64() * 1e9 / n as f64
}
fn main() {
    let edges = [0, 1, 2, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX];
    for a in edges {
        for b in edges {
            check(a, b);
        }
    }
    let mut seed = 42;
    for _ in 0..100_000 {
        check(next(&mut seed), next(&mut seed));
    }
    println!("49 edge and 100000 pseudorandom pairs passed both implementations");
    let fs: [Leaf; 2] = [form_strict_sum, rust_sum];
    for f in fs {
        measure(f, 500_000);
    }
    let mut samples = [Vec::new(), Vec::new()];
    for round in 0..20 {
        for j in 0..2 {
            let k = (round + j) % 2;
            samples[k].push(measure(fs[k], 5_000_000));
        }
    }
    for (name, mut s) in ["strict", "rust"].into_iter().zip(samples) {
        s.sort_by(f64::total_cmp);
        println!(
            "{name}: median {:.3} ns/call (range {:.3}..{:.3}, 20 x 5000000)",
            (s[9] + s[10]) / 2.,
            s[0],
            s[19]
        );
    }
}
