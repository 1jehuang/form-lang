// check-tso-pool.py appends the original HAL modules and FrameAllocator methods.
// Only one bitmap-backed region. No pinned, shared or charged frames.
use std::io::{self, BufRead};
const PAGE_SIZE: u64 = frame_bump::PAGE;
const BASE: u64 = PAGE_SIZE;
const MAX_RECYCLED_FRAMES: usize = 0;
struct PhysFrame {
    addr: u64,
}
impl PhysFrame {
    fn from_raw(addr: u64) -> Self {
        Self { addr }
    }
}
struct Region {
    start: u64,
    len: u64,
}
mod dma_pins {
    pub fn defer_free_b(_: &mut (), _: bool, _: &(), _: u64) -> bool {
        false
    }
}
mod cowref {
    #[derive(PartialEq)]
    pub enum Put {
        Shared,
        Private,
    }
    pub fn put(_: u64) -> Put {
        Put::Private
    }
}
mod frame_charge {
    pub fn uncharge_bit(_: &mut [u64], _: &mut u64, _: usize, _: u64) {
        unreachable!()
    }
}
mod charge_domain {
    pub fn uncharge_owned(_: &mut [u64], _: &mut (), _: usize) {
        unreachable!()
    }
}
struct FrameAllocator {
    bitmap: Option<Box<[u64]>>,
    summary: Option<&'static mut [u64]>,
    bitmap_base: u64,
    bitmap_hint: usize,
    bitmap_free: u64,
    allocated_frames: u64,
    regions: [Region; 1],
    region_starts: [u64; 1],
    region_count: usize,
    recycled: [u64; 0],
    recycled_count: usize,
    unreclaimed_frames: u64,
    dma_pins: (),
    pins_hw: bool,
    pin_buckets: (),
    charged: Option<Box<[u64]>>,
    charge_owner: Option<Box<[u64]>>,
    charged_frames: u64,
    dom_counts: (),
}
impl FrameAllocator {
    fn coalesce_into_bump(&mut self, _: usize) {
        unreachable!()
    }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut it = line.split_whitespace().map(|x| x.parse::<u64>().unwrap());
        let [op, n, cursor, from, f] = std::array::from_fn(|_| it.next().unwrap());
        let bitmap: Box<[u64]> = it.collect();
        let free: u64 = bitmap.iter().map(|w| w.count_ones() as u64).sum();
        let mut pool = FrameAllocator {
            bitmap: Some(bitmap),
            summary: None,
            bitmap_base: BASE,
            bitmap_hint: from as usize,
            bitmap_free: free,
            allocated_frames: cursor - free,
            region_starts: [BASE],
            region_count: 1,
            regions: [Region {
                start: BASE + cursor * PAGE_SIZE,
                len: (n - cursor) * PAGE_SIZE,
            }],
            recycled: [],
            recycled_count: 0,
            unreclaimed_frames: 0,
            dma_pins: (),
            pins_hw: false,
            pin_buckets: (),
            charged: None,
            charge_owner: None,
            charged_frames: 0,
            dom_counts: (),
        };
        if op == 4 {
            let size = pool.bitmap.as_ref().unwrap().len().div_ceil(64);
            assert!(pool.enable_summary(Box::leak(vec![0; size].into_boxed_slice())));
        }
        let addr = BASE + f * PAGE_SIZE;
        let bm = pool.bitmap.as_deref_mut().unwrap();
        let result = match op {
            0 | 4 => pool.alloc_frame().map(|p| p.addr),
            5 => pool.alloc_contiguous(f).map(|p| p.addr),
            1 => pool
                .try_dealloc_frame_inner(PhysFrame { addr })
                .then_some(addr),
            2 => frame_bitmap::take_free(bm, from as usize)
                .map(|(w, b)| frame_bitmap::frame_addr(BASE, w, b)),
            3 => frame_bitmap::release(bm, (f / 64) as usize, f % 64).then_some(addr),
            _ => unreachable!(),
        };
        let r = &pool.regions[0];
        print!("{} {} {}", result.unwrap_or(0), r.start, r.len);
        for w in pool.bitmap.unwrap().iter() {
            print!(" {w}");
        }
        println!();
    }
}
