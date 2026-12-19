//! Built in a scratch directory by check-tso-reclaim.py.
#![allow(dead_code, unused_imports, unused_variables)]
mod sync {
    pub use std::sync::atomic::*;
}
mod pcid_reuse;
mod pt_core;
mod rootset_plan;
mod tlb_ack;
mod tlb_plan;
mod tlb_protocol;
mod tlb_retire;
use pt_core::hands_out_shared;
use sync::{AtomicBool, AtomicU64, Ordering};
use tlb_plan::{FlushCaps, FlushOp, plan_all};
use tlb_protocol::{GenCells, Initiator, Responder, respond};
use tlb_retire::{Reclaim, may_retire};

const ROOT: u64 = 0x1000;
const OLD: u64 = 0x3000;
const PRIVATE: u64 = pt_core::USER_MIN;
const CACHE: u64 = PRIVATE + 0x1000;
const SHM: u64 = CACHE + 0x1000;
static STALE_SEQ: AtomicU64 = AtomicU64::new(1);
static EXPECT_SHARED_DROP: AtomicBool = AtomicBool::new(false);
pub struct PhysFrame(u64);
impl PhysFrame {
    fn from_cleared_leaf(x: u64) -> Self {
        Self(x)
    }
}
include!("paging_items.rs");

// Host backing for the x86_64 paging adapters. No shared frame allocator.
mod active {
    use super::*;
    mod mm {
        use super::*;
        pub struct SharedFrame(u64);
        impl SharedFrame {
            pub fn from_shared_leaf(x: u64) -> Self {
                Self(x)
            }
        }
        pub fn shared_dec(frame: SharedFrame) {
            assert_eq!(frame.0, OLD);
            assert!(
                EXPECT_SHARED_DROP.swap(false, Ordering::SeqCst),
                "unexpected shared release"
            );
        }
    }
    fn read_cr3() -> u64 {
        ROOT
    }
    fn fork_mapping_locked(_: u64) -> bool {
        false
    }
    mod pt_share_hw {
        pub fn private_path(_: u64, _: u64) -> Result<(), ()> {
            Ok(())
        }
    }
    struct ActiveTables;
    mod walk {
        use super::*;
        pub(super) fn unmap_4k_entry_in(_: &mut ActiveTables, root: u64, va: u64) -> Option<u64> {
            assert_eq!(root, ROOT);
            let flags = match va {
                PRIVATE => pt_core::PageFlags::USER_RW.0,
                CACHE => pt_core::PageFlags::USER_RO.0 | pt_core::FLAG_SHARED,
                SHM => pt_core::PageFlags::USER_RO.0 | pt_core::FLAG_SHARED | pt_core::FLAG_SHM,
                _ => return None,
            };
            Some(OLD | flags)
        }
    }
    include!("active.rs");
}

// Three CPUs. First attempt delayed on CPU 1, then its old ACK arrives on
// the retry. CPU 2 always responds synchronously. Use the production cells.
mod tlb {
    use super::*;
    use std::cell::RefCell;
    pub struct Machine {
        req: AtomicU64,
        ack: [AtomicU64; 3],
        pub round: u64,
        pub drop: bool,
        pub stale: [bool; 3],
        answering: usize,
    }
    impl Machine {
        fn cells(&self) -> GenCells<'_> {
            GenCells {
                req: &self.req,
                ack: &self.ack,
            }
        }
        fn round(&mut self) -> bool {
            self.stale = [true; 3];
            self.stale[0] = false; // local full flush before lock
            let mut g = self.cells().read();
            let ok = tlb_ack::shootdown_rounds(&mut g, self, 0, 1, 1);
            assert!(!ok || self.stale == [false; 3], "old-ack");
            ok
        }
    }
    impl Initiator for Machine {
        fn cpus(&self) -> usize {
            3
        }
        fn self_index(&self) -> usize {
            0
        }
        fn is_target(&self, _: usize) -> bool {
            true
        }
        fn local_flush(&mut self, _: u64) {}
        fn publish(&mut self, g: u64) {
            self.cells().publish(g);
            self.round += 1;
        }
        fn send_ipi(&mut self, c: usize) {
            if c == 1 && (self.drop || self.round % 2 == 1) {
                return;
            }
            self.answering = c;
            respond(self, c);
            if c == 1 {
                self.cells().ack(c, self.cells().read() - 1);
            }
        }
        fn relax(&mut self) {
            if !self.drop && self.round % 2 == 0 {
                self.answering = 1;
                respond(self, 1);
            }
        }
        fn acked(&self, c: usize) -> u64 {
            self.cells().acked(c)
        }
    }
    impl Responder for Machine {
        fn read_gen(&mut self) -> u64 {
            self.cells().read()
        }
        fn flush_all(&mut self) {
            self.stale[self.answering] = false;
        }
        fn ack(&mut self, c: usize, g: u64) {
            self.cells().ack(c, g);
        }
    }
    thread_local! { pub static M: RefCell<Machine> = RefCell::new(Machine {
        req: AtomicU64::new(0), ack: Default::default(), round: 0,
        drop: false, stale: [true;3], answering: 0,
    }); }
    pub fn flush_root_cpus(root: u64) -> bool {
        assert_eq!(root, ROOT);
        M.with_borrow_mut(Machine::round)
    }
    pub fn flush_all_cpus_scoped(user: bool) -> bool {
        assert!(!user);
        M.with_borrow_mut(Machine::round)
    }
}

struct Race(u64, u64);
impl Responder for Race {
    fn read_gen(&mut self) -> u64 {
        self.0
    }
    fn flush_all(&mut self) {
        self.0 += 1;
    } // next writer publishes just after flush
    fn ack(&mut self, _: usize, g: u64) {
        self.1 = g;
    }
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("table") {
        for a in [0, 1, 2, u64::MAX - 1, u64::MAX] {
            for b in [0, 1, 2, u64::MAX - 1, u64::MAX] {
                for i in [0, 1] {
                    for flag in [false, true] {
                        println!(
                            "{} {}",
                            tlb_ack::blocks(i, 0, flag, a, b),
                            may_retire(a, ROOT, b, ROOT + i as u64 * ROOT, flag)
                        );
                    }
                }
            }
        }
        return;
    }
    let mut race = Race(5, 0);
    respond(&mut race, 1);
    assert_eq!(race.1, 5, "late-sample");
    for p in 1..=2047 {
        assert_eq!(pcid_reuse::reuse_flush(p), (p, p | 2048), "partner");
    }
    for pcide in [false, true] {
        for invpcid in [false, true] {
            assert!(
                matches!(
                    plan_all(FlushCaps { pcide, invpcid }),
                    FlushOp::InvpcidAll | FlushOp::Cr4PgeToggle
                ),
                "full"
            );
        }
    }
    use active::*;
    let clear = || unmap_4k_stale(PRIVATE).unwrap();
    let leaf = clear();
    let ok = flush_stale(ROOT);
    assert!(matches!(
        retire_stale(leaf, &ok),
        Some(Unmapped::Owned(PhysFrame(OLD)))
    ));
    tlb::M.with_borrow(|m| assert_eq!(m.round, 2));
    assert!(retire_stale(clear(), &ok).is_none(), "earlier receipt");
    assert!(
        retire_stale(clear(), &flush_stale(ROOT * 2)).is_none(),
        "wrong-root"
    );
    tlb::M.with_borrow_mut(|m| m.drop = true);
    assert!(
        retire_stale(clear(), &flush_stale(ROOT)).is_none(),
        "timeout"
    );
    let shared = unmap_4k_stale(CACHE).unwrap();
    assert!(retire_stale(shared, &flush_stale(ROOT)).is_none(), "timeout");
    tlb::M.with_borrow_mut(|m| m.drop = false);
    // Both drop a reference after ACK. Only a cache leaf returns the unit marker.
    for va in [CACHE, SHM] {
        let leaf = unmap_4k_stale(va).unwrap();
        let receipt = flush_stale(ROOT);
        EXPECT_SHARED_DROP.store(true, Ordering::SeqCst);
        let result = retire_stale(leaf, &receipt);
        assert!(
            !EXPECT_SHARED_DROP.load(Ordering::SeqCst),
            "missing shared release"
        );
        assert!(
            matches!((va, result), (CACHE, Some(Unmapped::Shared)) | (SHM, None)),
            "shared-marker"
        );
    }
    STALE_SEQ.store(u64::MAX, Ordering::SeqCst);
    assert!(
        retire_stale(clear(), &flush_stale(ROOT)).is_none(),
        "saturated"
    );
    println!("HAL deferred unmap, retry, nested ACK, timeout, exhaustion and PCID plans passed");
}
