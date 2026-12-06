/// Copies exactly 4096 bytes from `src` to `dst`.
///
/// # Safety
/// The caller must provide disjoint spans of ordinary memory, with 4096
/// bytes valid for reading at `src` and for writing at `dst`. Both spans
/// must remain valid, and accesses must obey Rust's aliasing and data-race
/// rules for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn trial_copy(dst: *mut u8, src: *const u8) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, 4096) }
}
