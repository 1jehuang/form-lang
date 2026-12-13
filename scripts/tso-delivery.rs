// Template for check-tso-delivery.py. Source hooks marked @@ are injected
// verbatim. Host records port writes instead of issuing privileged operations.
#![allow(dead_code, unused_imports, unused_macros)]
extern crate alloc;
extern crate self as hal;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use Ordering::SeqCst;

// @@modules
// @@kick_cpu
mod cost {
    pub const OP_OTHER: () = ();
    pub fn scope(_: ()) -> String { String::new() }
    pub enum Cost { LockAcquire, LockSpin }
    pub fn add(_: Cost, _: u64) {}
}
mod ipi_quota { pub fn charge() {} }
mod percpu {
    use super::*;
    pub use crate::tlb::MAX_CPUS;
    pub static ME: AtomicUsize = AtomicUsize::new(0);
    pub fn cpu_id() -> usize { ME.load(SeqCst) }
    pub fn online() -> usize { 2 }
    pub fn ap_entry_allowed() -> bool { false }
    pub static NEED_RESCHED: [AtomicBool; MAX_CPUS] = [const { AtomicBool::new(false) }; MAX_CPUS];
    pub static RESCHED_IPIS: [AtomicU64; MAX_CPUS] = [const { AtomicU64::new(0) }; MAX_CPUS];
    // @@RESCHED_VECTOR
    // @@send_resched_ipi_charged
    // @@handle_resched_ipi
}
mod tlb {
    use super::*;
    // @@MAX_CPUS
    pub static ONLINE: [AtomicBool; MAX_CPUS] = [const { AtomicBool::new(false) }; MAX_CPUS];
    pub static APIC_ID: [AtomicU32; MAX_CPUS] = [const { AtomicU32::new(u32::MAX) }; MAX_CPUS];
    static LAPIC: AtomicU64 = AtomicU64::new(0xFEE0_0000);
    pub fn service_pending() {}
    // @@send_vector
}
mod lapic {
    use super::*;
    pub static X2: AtomicBool = AtomicBool::new(false);
    pub static ACK: AtomicUsize = AtomicUsize::new(0);
    pub static WRITES: std::sync::Mutex<Vec<(usize,u64)>> = std::sync::Mutex::new(Vec::new());
    struct Recorder;
    impl port::ApicPort for Recorder {
        fn rdmsr(&mut self, _: u32) -> u64 { unreachable!() }
        fn mmio_read(&mut self, _: usize) -> u32 { unreachable!() }
        fn wrmsr(&mut self, reg: u32, v: u64) { WRITES.lock().unwrap().push((reg as usize,v)); }
        fn mmio_write(&mut self, addr: usize, v: u32) { WRITES.lock().unwrap().push((addr,v as u64)); }
    }
    pub fn send_ipi(base: u64, dest: u32, low: u32) {
        port::send_ipi_with(&mut Recorder, X2.load(SeqCst), base, dest, low)
    }
    pub fn eoi() { ACK.fetch_add(1, SeqCst); }
}

// Host environment for the *actual* tasks::pick. No NIC events, no
// competing work, no paging switch. net_irq_live prevents deadlock recovery.
use spinlock::{SpinLock, SpinLockGuard};
use runq::{Kicker, RunQueue, WaitOn};
struct Life { draining: bool, base: u64 }
struct Sched { rq: RunQueue, life: Life, bsp_idle: Option<Option<u64>> }
static LOCK: std::sync::OnceLock<SpinLock<Sched>> = std::sync::OnceLock::new();
static STUCK_SINCE: AtomicU64 = AtomicU64::new(0);
static IDLE_WAKES: AtomicU64 = AtomicU64::new(0);
static IDLE_SPINS: AtomicU64 = AtomicU64::new(0);
const IO: WaitOn = WaitOn::Sleep;
const NET: WaitOn = WaitOn::Sleep;
const KEY: WaitOn = WaitOn::Futex(1, 0x7000);
// @@IDLE_SPIN_NS
// @@IDLE_BACKSTOP_NS
// @@pick
fn now_ns() -> u64 { 0 }
fn drain_pipe_wakes(_: &mut Sched) {}
fn kick_idle_aps(_: &Sched) {}
fn lost_wake_check(_: &Sched, _: Option<u64>, _: u64) -> bool { false }
fn note_oversleep(_: &Sched, _: u64, _: u64) {}
mod paging {
    pub fn active_pml4() -> u64 { unreachable!() }
    pub fn switch_pml4(_: u64) { unreachable!() }
}
// The host switches the current billing slot while SCHED is unlocked.
// Check the picker's capture, not the kernel's timing/accounting arithmetic.
mod stats {
    use super::*;
    pub struct BillingSlot(usize);
    static SLOTS: [BillingSlot; 2] = [BillingSlot(0), BillingSlot(1)];
    static CURRENT: AtomicUsize = AtomicUsize::new(0);
    pub static CHARGES: AtomicUsize = AtomicUsize::new(0);
    pub fn billing_slot() -> &'static BillingSlot { &SLOTS[CURRENT.load(SeqCst)] }
    pub fn change() { CURRENT.fetch_xor(1, SeqCst); }
    #[cfg(captured_billing)]
    pub fn idle(slot: &BillingSlot, _: u64) {
        assert_ne!(slot.0, CURRENT.load(SeqCst), "lost idle billing slot");
        CHARGES.fetch_add(1, SeqCst);
    }
    #[cfg(not(captured_billing))]
    pub fn idle(_: u64) { CHARGES.fetch_add(1, SeqCst); }
}
mod rng { pub fn rdtsc() -> u64 { 0 } }
mod trap {
    use super::*;
    pub fn take_device_irq() -> bool { false }
    pub fn net_irq_live() -> bool { true }
    pub fn idle_until_deadline(left: Option<u64>) -> bool {
        assert_eq!(left, Some(IDLE_BACKSTOP_NS));
        percpu::ME.store(1, SeqCst);
        let mut ap = LOCK.get().unwrap().try_lock().expect("SCHED still held");
        assert_eq!(ap.bsp_idle, Some(None));
        stats::change();
        assert_eq!(ap.rq.wake(KEY), 1);
        let x2 = lapic::X2.load(SeqCst);
        let id = tlb::APIC_ID[0].load(SeqCst);
        let writes = core::mem::take(&mut *lapic::WRITES.lock().unwrap());
        let expected = if x2 { vec![(0x830, (id as u64) << 32 | 0x40F4)] }
            else { vec![(0xFEE00310, (id as u64) << 24), (0xFEE00300, 0x40F4)] };
        assert_eq!(writes, expected, "resched ICR");
        // Inject hardware delivery before or after AP unlock.
        let guard = if x2 { Some(ap) } else { drop(ap); None };
        percpu::ME.store(0, SeqCst);
        percpu::handle_resched_ipi();
        drop(guard);
        true
    }
}
fn main() {
    let root = (1,0);
    let mut s = LOCK.get_or_init(|| SpinLock::new(Sched {
        rq: RunQueue::new(), life: Life { draining: false, base: 0 }, bsp_idle: None,
    })).lock();
    s.rq.pin_bsp(root);
    s.rq.set_kicker(Some(Kicker { ipi: kick_cpu, me: percpu::cpu_id, online: percpu::online() }));
    tlb::ONLINE[0].store(true, SeqCst);
    // First leave a stale kicked bit. Every subsequent pick must clear it.
    percpu::ME.store(1, SeqCst);
    tlb::APIC_ID[0].store(1, SeqCst);
    s.rq.enqueue(root);
    lapic::WRITES.lock().unwrap().clear();
    for (round, (x2, id)) in [(false,0), (false,254), (true,256), (true,0x12345678)]
        .into_iter().enumerate() {
        lapic::X2.store(x2, SeqCst);
        tlb::APIC_ID[0].store(id, SeqCst);
        percpu::ME.store(0, SeqCst);
        s.rq.block(root, &[KEY], None);
        assert_eq!(pick(&mut s), Some(root.0), "BSP repick");
        assert_eq!(IDLE_WAKES.load(SeqCst), round as u64 + 1);
        assert_eq!(stats::CHARGES.load(SeqCst), round+1, "missing idle charge");
        assert_eq!(lapic::ACK.load(SeqCst), round+1, "missing EOI");
        assert!(percpu::NEED_RESCHED[0].swap(false, SeqCst));
    }
}
