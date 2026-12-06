// Same host, ABI, inputs, and oracle for both frozen submissions.
#[cfg(not(feature = "assembly"))]
#[cfg_attr(feature = "first", path = "../rust_first.rs")]
#[cfg_attr(not(feature = "first"), path = "../rust.rs")]
mod candidate;
#[cfg(all(feature = "assembly", feature = "first"))]
core::arch::global_asm!(include_str!("../assembly_first.S"), options(att_syntax));
#[cfg(all(feature = "assembly", not(feature = "first")))]
core::arch::global_asm!(include_str!("../assembly.S"), options(att_syntax));
extern "C" {
    fn trial_copy(dst: *mut u8, src: *const u8);
}

fn main() {
    let mut n = 0;
    for seed in [1_u32, 703, 65537] {
        let mut rng = seed;
        let src: Vec<u8> = (0..4256)
            .map(|_| {
                rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
                (rng >> 24) as u8
            })
            .collect();
        let original = src.clone();
        for s in [8, 9, 31, 64, 127] {
            for d in [8, 9, 31, 64, 127] {
                let mut dst = vec![0x5a; 4256];
                // Distinguish both adjacent canaries from the neighboring source bytes.
                dst[d - 1] = !src[s - 1];
                dst[d + 4096] = !src[s + 4096];
                let mut expected = dst.clone();
                expected[d..d + 4096].copy_from_slice(&src[s..s + 4096]);
                unsafe {
                    trial_copy(dst.as_mut_ptr().add(d), src.as_ptr().add(s));
                }
                assert!(
                    dst == expected && src == original,
                    "seed={seed} src={s} dst={d}"
                );
                n += 1;
            }
        }
    }
    println!("{n} disjoint copy cases passed");
}
