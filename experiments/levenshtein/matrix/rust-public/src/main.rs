//! No Form kernels, input-specific shortcuts, or cached work across trials.
use rapidfuzz::distance::levenshtein as rf;
use std::{hint::black_box, time::Instant};

type Word<'a> = &'a [u8];
fn pairs(w: &[Word], mut score: impl FnMut(Word, Word) -> usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(w.len() * w.len().saturating_sub(1) / 2);
    for (i, a) in w.iter().enumerate() {
        for b in &w[i + 1..] {
            out.push(score(a, b));
        }
    }
    out
}

fn batch(w: &[Word]) -> Vec<usize> {
    let mut out = Vec::with_capacity(w.len() * w.len().saturating_sub(1) / 2);
    for (i, a) in w.iter().enumerate().take(w.len().saturating_sub(1)) {
        let scorer = rf::BatchComparator::new(a.iter().copied());
        for b in &w[i + 1..] {
            out.push(scorer.distance(b.iter().copied()));
        }
    }
    out
}

// Untimed, independent Wagner-Fischer oracle.
fn reference(a: Word, b: Word) -> usize {
    let mut row: Vec<_> = (0..=a.len()).collect();
    for (j, y) in b.iter().enumerate() {
        let mut diag = j;
        row[0] = j + 1;
        for (i, x) in a.iter().enumerate() {
            let old = row[i + 1];
            row[i + 1] = (old.min(row[i]) + 1).min(diag + usize::from(x != y));
            diag = old;
        }
    }
    row[a.len()]
}

type Run = fn(&[Word]) -> Vec<usize>;
const RUNS: &[(&str, Run)] = &[
    ("rapidfuzz-batch", batch),
    ("rapidfuzz", |w| {
        pairs(w, |a, b| rf::distance(a.iter().copied(), b.iter().copied()))
    }),
    ("rust-edlib", |w| {
        pairs(w, |a, b| rust_edlib::distance(a, b).unwrap())
    }),
    ("rust-edlib-hint", |w| {
        pairs(w, |a, b| {
            rust_edlib::distance_with_hint(a, b, a.len().max(b.len())).unwrap()
        })
    }),
    ("dist-whitelist", |w| {
        pairs(w, |a, b| dist_whitelist::levenshtein(a, b) as usize)
    }),
    ("triple_accel", |w| {
        pairs(w, |a, b| triple_accel::levenshtein(a, b) as usize)
    }),
    ("triple_accel-exp", |w| {
        pairs(w, |a, b| triple_accel::levenshtein_exp(a, b) as usize)
    }),
    ("strsimd", |w| {
        // Convert each ASCII input once, rather than validating UTF-8 for every pair.
        let strings: Vec<_> = w.iter().map(|s| std::str::from_utf8(s).unwrap()).collect();
        let mut out = Vec::with_capacity(w.len() * w.len().saturating_sub(1) / 2);
        for (i, a) in strings.iter().enumerate() {
            for b in &strings[i + 1..] {
                out.push(strsimd::levenshtein(a, b));
            }
        }
        out
    }),
    ("editdistancek", |w| pairs(w, editdistancek::edit_distance)),
];

fn main() {
    let mut args = std::env::args().skip(1);
    let input = std::fs::read(args.next().expect("input file")).unwrap();
    assert!(input.is_ascii());
    let mut w: Vec<_> = input
        .split(u8::is_ascii_whitespace)
        .filter(|s| !s.is_empty())
        .collect();
    w.sort_by_key(|s| s.len());
    let expected = pairs(&w, reference);
    let which = args.next().expect("candidate or all");
    let candidates: Vec<_> = RUNS
        .iter()
        .copied()
        .filter(|(name, _)| which == "all" || which.split(',').any(|n| n == *name))
        .collect();
    assert!(!candidates.is_empty());
    let mut samples = vec![Vec::new(); candidates.len()];
    for round in 0..34 {
        for j in 0..candidates.len() {
            let k = (j + round) % candidates.len();
            let (name, run) = candidates[k];
            let start = Instant::now();
            let got = black_box(run(black_box(&w)));
            let ms = start.elapsed().as_secs_f64() * 1000.;
            assert_eq!(got, expected, "{name}");
            samples[k].push((ms, got.iter().sum::<usize>()));
        }
    }
    for ((name, _), row) in candidates.iter().zip(samples) {
        for (ms, sum) in row {
            if which == "all" || which.contains(',') {
                print!("{name} ");
            }
            println!("{ms:.6} {sum}");
        }
    }
}
