//! Native samples only. The herd frontend cannot express the XADD result
//! register directly, so execute the exact instructions and observe it here.
use std::arch::asm;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::Barrier;

#[repr(align(64))]
struct Line(AtomicU64);

fn main() {
    let mem = [Line(0.into()), Line(0.into())];
    let old = [AtomicU64::new(0), AtomicU64::new(0)];
    let seen = [AtomicU64::new(0), AtomicU64::new(0)];
    let barrier = Barrier::new(3);
    let cases = ["CasRace", "CasSB", "CasFailSB", "XaddRace", "XaddSB"];
    const N: usize = 1000;
    std::thread::scope(|scope| {
        for i in 0..2 {
            let (mem, old, seen, barrier) = (&mem, &old, &seen, &barrier);
            scope.spawn(move || {
                for case in cases {
                    let race = case.ends_with("Race");
                    let dst = &mem[if race { 0 } else { i }].0;
                    for _ in 0..N {
                        barrier.wait();
                        if case == "CasFailSB" {
                            dst.store(1, Relaxed);
                        }
                        // SAFETY: aligned, live AtomicU64; only atomic 8-byte
                        // accesses race. No non-atomic aliases or flag users.
                        let mut value;
                        unsafe {
                            if case.starts_with("Cas") {
                                value = 0u64;
                                asm!("lock cmpxchg qword ptr [{addr}], {one}",
                                    addr = in(reg) dst.as_ptr(), one = in(reg) 1u64,
                                    inout("rax") value, options(nostack));
                            } else {
                                value = 1u64;
                                asm!("lock xadd qword ptr [{addr}], {v}",
                                    addr = in(reg) dst.as_ptr(), v = inout(reg) value,
                                    options(nostack));
                            }
                        }
                        if !race {
                            seen[i].store(mem[1 - i].0.load(Relaxed), Relaxed);
                        }
                        old[i].store(value, Relaxed);
                        barrier.wait();
                    }
                }
            });
        }
        for case in cases {
            for _ in 0..N {
                for x in &mem {
                    x.0.store(0, Relaxed);
                }
                barrier.wait();
                barrier.wait();
                print!(
                    "{case} {} {}",
                    mem[0].0.load(Relaxed),
                    mem[1].0.load(Relaxed)
                );
                if !case.ends_with("Race") {
                    print!(" {} {}", seen[0].load(Relaxed), seen[1].load(Relaxed));
                }
                println!(" {} {}", old[0].load(Relaxed), old[1].load(Relaxed));
            }
        }
    });
}
