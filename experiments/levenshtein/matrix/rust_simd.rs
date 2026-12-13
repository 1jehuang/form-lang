//! Single-threaded, byte-oriented all-pairs Levenshtein for sorted inputs.
//! Build with rustc --edition=2021 -O -C target-cpu=native rust_simd.rs.
use std::{arch::x86_64::*, hint::black_box, time::Instant};

#[cfg(not(target_feature = "avx2"))]
compile_error!("This benchmark requires AVX2");

type V = __m256i;
type Word<'a> = &'a [u8];
fn base(j: usize) -> usize {
    j * j.saturating_sub(1) / 2
}

// Consecutive blocks exchange horizontal differences at each text byte.
// Each vector lane is a different pattern; streams have independent states.
#[inline(always)]
unsafe fn sweep<const S: usize, const FIRST: bool, const LAST: bool, const BITS: usize>(
    texts: &[Word],
    eq: &[V; 256],
    carry: &mut [[V; 2]],
) -> [[V; 2]; S] {
    let ones = _mm256_set1_epi64x(-1);
    let zero = _mm256_setzero_si256();
    let one = match BITS {
        16 => _mm256_set1_epi16(1),
        32 => _mm256_set1_epi32(1),
        _ => _mm256_set1_epi64x(1),
    };
    // Store !Pv rather than Pv. The next !Pv is (Xv | Ph) & !Mh,
    // so the loop-carried update uses a single AVX2 ANDNOT after the OR.
    let mut state = [[zero, zero]; S];
    let n = texts[0].len();
    debug_assert!(texts.len() == S && texts.iter().all(|s| s.len() == n));
    debug_assert!(FIRST && LAST || carry.len() >= S * n);
    let add = |x, y| match BITS {
        16 => _mm256_add_epi16(x, y),
        32 => _mm256_add_epi32(x, y),
        _ => _mm256_add_epi64(x, y),
    };
    for i in 0..n {
        for t in 0..S {
            let [np, mv] = state[t];
            let pv = _mm256_xor_si256(np, ones);
            // Caller groups exactly S equal-length slices. The table covers every byte.
            let e = eq[*texts.get_unchecked(t).get_unchecked(i) as usize];
            let xv = _mm256_or_si256(e, mv);
            let [pin, nin] = if FIRST {
                [one, zero]
            } else {
                *carry.get_unchecked(i * S + t)
            };
            let e = _mm256_or_si256(e, nin);
            let xh = _mm256_or_si256(e, _mm256_xor_si256(add(_mm256_and_si256(e, pv), pv), pv));
            let mh = _mm256_and_si256(pv, xh);
            let ph = _mm256_or_si256(mv, _mm256_andnot_si256(xh, np));
            if !LAST {
                *carry.get_unchecked_mut(i * S + t) =
                    [_mm256_srli_epi64::<63>(ph), _mm256_srli_epi64::<63>(mh)];
            }
            let p = _mm256_or_si256(add(ph, ph), pin);
            let m = _mm256_or_si256(add(mh, mh), nin);
            state[t] = [
                _mm256_andnot_si256(m, _mm256_or_si256(xv, p)),
                _mm256_and_si256(p, xv),
            ];
        }
    }
    for x in &mut state {
        x[0] = _mm256_xor_si256(x[0], ones);
    }
    state
}

// Grouping and carry allocation here establish the unchecked indexing bounds.
fn group<const S: usize>(
    texts: &[Word],
    bits: usize,
    profiles: &[[V; 256]],
    carry: &mut [[V; 2]],
    masks: &[[u64; 4]],
    patterns: &[(usize, Word)],
    ids: &[usize],
    out: &mut [u32],
) {
    assert!(S > 0 && texts.len() == S && texts.iter().all(|s| s.len() == texts[0].len()));
    assert!(profiles.len() == 1 || texts[0].len() <= carry.len() / S);
    let mut scores = [[texts[0].len() as u32; 16]; S];
    for (b, eq) in profiles.iter().enumerate() {
        // SAFETY: distances passes S equal lengths, with scratch for MAX streams.
        let diffs = unsafe {
            match (bits, b == 0, b + 1 == profiles.len()) {
                (16, true, true) => sweep::<S, true, true, 16>(texts, eq, carry),
                (32, true, true) => sweep::<S, true, true, 32>(texts, eq, carry),
                (_, true, true) => sweep::<S, true, true, 64>(texts, eq, carry),
                (_, true, false) => sweep::<S, true, false, 64>(texts, eq, carry),
                (_, false, true) => sweep::<S, false, true, 64>(texts, eq, carry),
                (_, false, false) => sweep::<S, false, false, 64>(texts, eq, carry),
            }
        };
        for t in 0..S {
            // Each positive/negative bit adjusts the distance from the empty pattern.
            let [pos, neg]: [[u64; 4]; 2] = unsafe { std::mem::transmute(diffs[t]) };
            for k in 0..patterns.len() {
                let slot = k * bits / 64;
                let mask = masks[b][slot] & ((u64::MAX >> (64 - bits)) << (k * bits % 64));
                scores[t][k] += (pos[slot] & mask).count_ones();
                scores[t][k] -= (neg[slot] & mask).count_ones();
            }
        }
    }
    for t in 0..S {
        for (k, &(i, _)) in patterns.iter().enumerate() {
            if i < ids[t] {
                out[base(ids[t]) + i] = scores[t][k];
            }
        }
    }
}

fn distances<const MAX: usize>(words: &[Word]) -> Vec<u32> {
    assert!((1..=4).contains(&MAX));
    assert!(words.is_sorted_by_key(|s| s.len()));
    let mut out = vec![0; base(words.len())];
    let mut rest = Vec::new();
    let mut unary = Vec::new();
    for (i, &w) in words.iter().enumerate() {
        if w.iter().all(|&c| c == w[0]) {
            unary.push(i)
        } else {
            rest.push((i, w))
        }
    }
    // Against a repeated byte, all occurrences up to the shorter length can match.
    for (k, &j) in unary.iter().enumerate() {
        for &i in &unary[..k] {
            let matches = if words[i].first() == words[j].first() {
                words[i].len()
            } else {
                0
            };
            out[base(j) + i] = (words[j].len() - matches) as u32;
        }
    }
    for &(j, w) in &rest {
        let mut hist = [0usize; 256];
        for &c in w {
            hist[c as usize] += 1;
        }
        for &i in &unary {
            let n = words[i].len();
            let count = words[i].first().map_or(0, |&c| hist[c as usize]);
            out[base(j.max(i)) + i.min(j)] = (w.len().max(n) - n.min(count)) as u32;
        }
    }
    let n = rest.len();
    if n < 2 {
        return out;
    }
    let texts: Vec<_> = rest.iter().map(|x| x.1).collect();
    let ids: Vec<_> = rest.iter().map(|x| x.0).collect();
    // Minimize the number of vector byte updates over contiguous batches.
    // A batch may hold 16 short patterns, 8 medium ones or 4 multi-block ones.
    let mut widths = vec![1; n];
    let mut cost = vec![usize::MAX; n];
    cost[n - 1] = 0;
    let mut bytes = 0;
    for i in (0..n - 1).rev() {
        bytes += texts[i + 1].len();
        for k in 1..=16.min(n - 1 - i) {
            let m = texts[i + k - 1].len();
            if (k > 8 && m > 16) || (k > 4 && m > 32) {
                break;
            }
            let steps = bytes * m.div_ceil(64) + cost[i + k];
            if steps <= cost[i] {
                cost[i] = steps;
                widths[i] = k;
            }
        }
    }
    let zero = unsafe { _mm256_setzero_si256() };
    let mut carry = vec![[zero; 2]; MAX * texts[n - 1].len()];
    let mut i = 0;
    while i < n - 1 {
        let k = widths[i];
        let bits = if k > 8 {
            16
        } else if k > 4 {
            32
        } else {
            64
        };
        let blocks = texts[i + k - 1].len().div_ceil(64);
        let mut eq = vec![[zero; 256]; blocks];
        let mut masks = vec![[0u64; 4]; blocks];
        for (lane, &s) in texts[i..i + k].iter().enumerate() {
            let slot = lane * bits / 64;
            for (p, &c) in s.iter().enumerate() {
                let bit = 1u64 << ((lane * bits + p) % 64);
                // V and [u64;4] have the same size and all bit patterns are valid.
                let entry =
                    unsafe { &mut *(&mut eq[p / 64][c as usize] as *mut V).cast::<[u64; 4]>() };
                entry[slot] |= bit;
                masks[p / 64][slot] |= bit;
            }
        }
        let mut j = i + 1;
        while j < n {
            let mut streams = 1;
            while streams < MAX && j + streams < n && texts[j + streams].len() == texts[j].len() {
                streams += 1;
            }
            macro_rules! call {
                ($s:literal) => {
                    group::<$s>(
                        &texts[j..j + $s],
                        bits,
                        &eq,
                        &mut carry,
                        &masks,
                        &rest[i..i + k],
                        &ids[j..j + $s],
                        &mut out,
                    )
                };
            }
            match streams {
                4 => call!(4),
                3 => call!(3),
                2 => call!(2),
                _ => call!(1),
            }
            j += streams;
        }
        i += k;
    }
    out
}

fn reference(words: &[Word]) -> Vec<u32> {
    let mut out = Vec::new();
    for (j, b) in words.iter().enumerate() {
        for a in &words[..j] {
            let mut dp: Vec<_> = (0..=a.len() as u32).collect();
            for (i, y) in b.iter().enumerate() {
                let mut diag = dp[0];
                dp[0] = i as u32 + 1;
                for (k, x) in a.iter().enumerate() {
                    let above = dp[k + 1];
                    dp[k + 1] = (above.min(dp[k]) + 1).min(diag + u32::from(x != y));
                    diag = above;
                }
            }
            out.push(dp[a.len()]);
        }
    }
    out
}

fn main() {
    let input = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let mut w: Vec<_> = input
        .split(u8::is_ascii_whitespace)
        .filter(|x| !x.is_empty())
        .collect();
    w.sort_by_key(|x| x.len());
    let expected = reference(&w);
    let mut samples = Vec::with_capacity(34);
    for _ in 0..34 {
        let start = Instant::now();
        let result = black_box(distances::<4>(black_box(&w)));
        let elapsed = start.elapsed().as_secs_f64() * 1000.;
        assert_eq!(result, expected);
        samples.push((elapsed, result.iter().map(|&x| u64::from(x)).sum::<u64>()));
    }
    for (elapsed, sum) in samples {
        println!("{elapsed:.6} {sum}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn boundaries_and_stream_tails() {
        let mut seed = 42u32;
        let mut words = vec![
            vec![],
            vec![],
            vec![0; 64],
            vec![255; 129],
            b"abc".to_vec(),
            b"abc".to_vec(),
        ];
        for (n, count) in [
            (16, 17),
            (17, 4),
            (31, 4),
            (32, 9),
            (33, 3),
            (63, 2),
            (64, 5),
            (65, 4),
            (127, 3),
            (128, 1),
            (129, 5),
            (257, 3),
            (750, 5),
        ] {
            for k in 0..count {
                words.push(
                    (0..n)
                        .map(|_| {
                            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                            (seed >> 24) as u8 & if k % 2 == 0 { 3 } else { 255 }
                        })
                        .collect(),
                );
            }
        }
        words.sort_by_key(Vec::len);
        let w: Vec<_> = words.iter().map(Vec::as_slice).collect();
        let expected = reference(&w);
        for n in 0..=w.len() {
            assert_eq!(distances::<4>(&w[..n]), expected[..base(n)]);
        }
        assert_eq!(distances::<1>(&w), expected);
        assert_eq!(distances::<2>(&w), expected);
        assert_eq!(distances::<3>(&w), expected);
    }
}
