use std::{arch::global_asm, hint::black_box, time::Instant};

const FRAME: usize = 4096;
global_asm!(include_str!("checked.S"), mutant = const cfg!(feature="frame4097") as usize);
global_asm!(include_str!("leaf.S"));
extern "C" {
    fn form_copy(dst: *mut u8, src: *const u8);
}

#[inline(never)]
unsafe extern "C" fn rust_copy(dst: *mut u8, src: *const u8) {
    std::ptr::copy_nonoverlapping(src, dst, FRAME);
}
fn next(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}
// Both buffers include mapped padding, even for the deliberately overlong mutant.
fn check_copy() {
    let mut seed = 0x82ecc74a395f2601;
    let mut src = [0u8; FRAME + 128];
    for b in &mut src {
        *b = next(&mut seed) as u8;
    }
    for s in 1..=64 {
        for d in 1..=64 {
            let canary = !src[s + FRAME];
            let mut expected = [canary; FRAME + 128];
            expected[d..d + FRAME].copy_from_slice(&src[s..s + FRAME]);
            for f in [
                rust_copy as unsafe extern "C" fn(*mut u8, *const u8),
                form_copy,
            ] {
                let mut actual = [canary; FRAME + 128];
                unsafe {
                    f(actual.as_mut_ptr().add(d), src.as_ptr().add(s));
                }
                assert!(
                    actual == expected,
                    "frame payload or canary changed at src={s} dst={d}"
                );
            }
        }
    }
}
extern "C" {
    fn form_sum(a: *const u64, n: usize) -> u64;
    fn form_find(a: *const u8, n: usize, needle: u8) -> usize;
}
#[inline(never)]
unsafe extern "C" fn rust_sum(a: *const u64, n: usize) -> u64 {
    std::slice::from_raw_parts(a, n)
        .iter()
        .copied()
        .fold(0, u64::wrapping_add)
}
#[inline(never)]
unsafe extern "C" fn rust_find(a: *const u8, n: usize, v: u8) -> usize {
    std::slice::from_raw_parts(a, n)
        .iter()
        .position(|&b| b == v)
        .unwrap_or(n)
}
fn check_reads() {
    let mut seed = 0x726b4b;
    let mut a = [0u64; 1024];
    let mut b = [0u8; 1024];
    for x in &mut a {
        *x = next(&mut seed);
    }
    a[..2].copy_from_slice(&[u64::MAX, 1]);
    for n in 0..=a.len() {
        let expected = a[..n].iter().map(|&v| v as u128).sum::<u128>() as u64;
        unsafe {
            assert_eq!(form_sum(a.as_ptr(), n), expected);
            assert_eq!(rust_sum(a.as_ptr(), n), expected);
        }
    }
    let check = |a: &[u8], v: u8, expected| unsafe {
        assert_eq!(form_find(a.as_ptr(), a.len(), v), expected);
        assert_eq!(rust_find(a.as_ptr(), a.len(), v), expected);
    };
    for n in 0..=256 {
        for i in 0..=n {
            b[..n].fill(0);
            if i < n {
                b[i] = 1;
                b[n - 1] = 1;
            }
            check(&b[..n], 1, i);
        }
    }
    for _ in 0..1024 {
        let n = next(&mut seed) as usize % 1025;
        for x in &mut b[..n] {
            *x = next(&mut seed) as u8;
        }
        let v = next(&mut seed) as u8;
        check(&b[..n], v, b[..n].iter().position(|&x| x == v).unwrap_or(n));
    }
}
// Alternate first implementation each round. Time the same number of calls and
// same fixture. Report per-call medians and full observed range, not cycle bounds.
fn bench(name: &str, mut run: impl FnMut(bool)) {
    const N: usize = 8192;
    let mut times = [Vec::new(), Vec::new()];
    for round in 0..13 {
        for j in 0..2 {
            let k = (round + j) % 2;
            let start = Instant::now();
            for _ in 0..N {
                run(k == 1);
            }
            let t = start.elapsed().as_nanos() as f64 / N as f64;
            if round != 0 {
                times[k].push(t);
            }
        }
    }
    print!("{name}");
    for (name, mut ts) in ["Rust", "GAS"].into_iter().zip(times) {
        ts.sort_by(f64::total_cmp);
        print!(
            " {name} {:.2} [{:.2},{:.2}]",
            (ts[5] + ts[6]) / 2.,
            ts[0],
            ts[11]
        );
    }
    println!(" ns/call");
}
fn main() {
    check_copy();
    check_reads();
    println!("boundary, canary and seeded comparisons passed");
    let mut seed = 0x2e21;
    let a: [u64; 512] = std::array::from_fn(|_| next(&mut seed));
    bench("sum/512", |asm| unsafe {
        black_box((if asm { form_sum } else { rust_sum })(
            black_box(a.as_ptr()),
            black_box(a.len()),
        ));
    });
    for (name, i) in [
        ("first", 0),
        ("middle", 2048),
        ("last", 4095),
        ("absent", 4096),
    ] {
        let mut b = [0u8; 4096];
        if i < b.len() {
            b[i] = 1;
        }
        bench(name, |asm| unsafe {
            black_box((if asm { form_find } else { rust_find })(
                black_box(b.as_ptr()),
                black_box(b.len()),
                black_box(1),
            ));
        });
    }
    let src: [u8; FRAME + 1] = std::array::from_fn(|_| next(&mut seed) as u8);
    let mut dst = [0; FRAME + 1];
    bench("copy/4096", |asm| unsafe {
        (if asm { form_copy } else { rust_copy })(
            black_box(dst.as_mut_ptr()),
            black_box(src.as_ptr()),
        );
        black_box(&dst);
    });
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn frame_canary() {
        check_copy();
    }
    #[test]
    fn read_cases() {
        check_reads();
    }
}
