use std::{arch::global_asm, hint::black_box, time::Instant};
global_asm!(include_str!("../sum.S"));
global_asm!(concat!(
    include_str!("../form-fixed.inc"),
    "\n",
    include_str!("../form-peeled.inc"),
    "\n",
    include_str!("../form-dispatch.inc")
));
extern "C" {
    fn form_race_sum(p: *const u64, n: usize) -> u64;
    fn form_aligned_sum(p: *const u64, n: usize) -> u64;
    fn form_vector_sum(p: *const u64, n: usize) -> u64;
    fn form_fixed_sum(p: *const u64, n: usize) -> u64;
}
type Leaf = unsafe extern "C" fn(*const u64, usize) -> u64;
// Rust gets the same AVX2 capability as the assembly, and an equally specialized 512-word entry.
#[no_mangle]
#[inline(never)]
unsafe extern "C" fn rust_original(p: *const u64, n: usize) -> u64 {
    std::slice::from_raw_parts(p, n)
        .iter()
        .copied()
        .fold(0, u64::wrapping_add)
}
#[no_mangle]
#[inline(never)]
#[target_feature(enable = "avx2")]
unsafe extern "C" fn rust_dynamic(p: *const u64, n: usize) -> u64 {
    std::slice::from_raw_parts(p, n)
        .iter()
        .copied()
        .fold(0, u64::wrapping_add)
}
#[no_mangle]
#[inline(never)]
#[target_feature(enable = "avx2")]
unsafe extern "C" fn rust_fixed(p: *const u64, _: usize) -> u64 {
    (&*(p as *const [u64; 512]))
        .iter()
        .copied()
        .fold(0, u64::wrapping_add)
}
#[no_mangle]
#[inline(never)]
#[target_feature(enable = "avx2")]
unsafe extern "C" fn rust_dispatch(p: *const u64, n: usize) -> u64 {
    if n == 512 {
        rust_fixed(p, n)
    } else {
        rust_dynamic(p, n)
    }
}
#[repr(align(64))]
struct Data([u64; 1040]);
#[inline(never)]
fn sample(f: Leaf, p: *const u64, n: usize, iters: usize) -> f64 {
    let f = black_box(f);
    let now = Instant::now();
    for _ in 0..iters {
        black_box(unsafe { f(black_box(p), black_box(n)) });
    }
    now.elapsed().as_nanos() as f64 / iters as f64
}
fn main() {
    assert!(is_x86_feature_detected!("avx2"));
    let mut rng = 123u64;
    let mut a = Data([0; 1040]);
    for x in &mut a.0 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        *x = rng;
    }
    const N: usize = 8;
    let fs: [(&str, Leaf); N] = [
        ("Rust-original", rust_original),
        ("Rust-dynamic", rust_dynamic),
        ("asm-dynamic", form_vector_sum),
        ("Rust-fixed", rust_fixed),
        ("FormLang-fixed", form_fixed_sum),
        ("FormLang-peeled", form_aligned_sum),
        ("FormLang-slice", form_race_sum),
        ("Rust-dispatch", rust_dispatch),
    ];
    for i in 0..8 {
        for n in 0..=1024 {
            let s = &a.0[i..i + n];
            let expected = s.iter().map(|x| *x as u128).sum::<u128>() as u64;
            for (k, (name, f)) in fs.iter().enumerate() {
                if k < 3 || k >= 6 || n == 512 {
                    assert_eq!(
                        unsafe { f(s.as_ptr(), n) },
                        expected,
                        "{name} offset={i} count={n}"
                    );
                }
            }
        }
    }
    for off in 0..4 {
        let mut basis = Data([0; 1040]);
        for i in 0..512 {
            basis.0[off + i] = u64::MAX;
            assert_eq!(
                unsafe { form_race_sum(basis.0.as_ptr().add(off), 512) },
                u64::MAX
            );
            basis.0[off + i] = 0;
        }
    }
    println!("2048 one-hot fixtures passed");
    println!(
        "passed 8200 variable-length fixtures, fixed implementations checked on eight alignments"
    );
    let warm = Instant::now();
    while warm.elapsed().as_secs_f64() < 0.5 {
        black_box(sample(rust_dynamic, a.0.as_ptr(), 512, 8192));
    }
    for off in [0, 1, 2, 3] {
        let p = a.0[off..].as_ptr();
        let mut t = [const { Vec::<f64>::new() }; N];
        for r in 0..40 {
            for j in 0..N {
                let k = (r + (if r / N % 2 == 0 { j } else { N - 1 - j })) % N;
                let ns = sample(fs[k].1, p, 512, 16384);
                if r >= 16 {
                    t[k].push(ns);
                }
            }
        }
        let wins = t[5].iter().zip(&t[3]).filter(|(a, b)| a < b).count();
        let dw = t[6].iter().zip(&t[7]).filter(|(a, b)| a < b).count();
        println!(
            "offset={}B FormLang-slice wins vs Rust-dispatch {dw}/24 paired rounds",
            off * 8
        );
        println!(
            "offset={}B FormLang-peeled wins vs Rust-fixed {wins}/24 paired rounds",
            off * 8
        );
        for (i, v) in t.iter_mut().enumerate() {
            v.sort_by(f64::total_cmp);
            println!(
                "{:<15} median {:.3} ns/call range [{:.3},{:.3}]",
                fs[i].0,
                (v[11] + v[12]) / 2.,
                v[0],
                v[23]
            );
        }
    }
}
