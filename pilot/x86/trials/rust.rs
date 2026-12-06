/// Copies exactly 4096 bytes from `src` to `dst`.
///
/// # Safety
/// The spans must be disjoint and valid for reading and writing, respectively,
/// for 4096 bytes. The caller must prevent conflicting concurrent accesses.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn trial_copy(dst: *mut u8, src: *const u8) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, 4096) }
}
