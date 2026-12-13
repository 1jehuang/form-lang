"""Translate the supplied 8-lane Rust source into a four-lane AVX2 experiment."""

import hashlib
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text().strip()
if (
    hashlib.sha256(source.encode()).hexdigest()
    != "eeccc349859e0c1e19543ca8dd146b210cd010f66c13f7831faa77e84f8e1e62"
):
    raise SystemExit(
        "expected the reviewed stacked Rust snippet, without the surrounding message"
    )


def splice(start, end, replacement):
    global source
    i = source.index(start)
    j = source.index(end, i)
    source = source[:i] + replacement + source[j:]


splice(
    "//!", "#![allow", "//! Experimental AVX2 adaptation, not an AVX-512 measurement.\n"
)
splice(
    "#[cfg(not(all(",
    "const MAXH:",
    """#[cfg(not(target_feature="avx2"))]
compile_error!("requires AVX2");
type I = __m256i;
const W: usize = 4;
""",
)
splice(
    "    _mm512_ternarylogic",
    "#[inline(always)]\nunsafe fn ld",
    """    match IMM {
        0xfe => _mm256_or_si256(a,_mm256_or_si256(b,c)),
        0xbe => _mm256_or_si256(_mm256_xor_si256(a,b),c),
        0x54 => _mm256_andnot_si256(c,_mm256_or_si256(a,b)),
        0x80 => _mm256_and_si256(a,_mm256_and_si256(b,c)),
        0xca => _mm256_or_si256(_mm256_and_si256(a,b),_mm256_andnot_si256(a,c)),
        0x75 => _mm256_or_si256(_mm256_andnot_si256(b,a),_mm256_xor_si256(c,_mm256_set1_epi64x(-1))),
        _ => unreachable!(),
    }
}
#[inline(always)]
unsafe fn shift(a:I, b:I) -> I {
    _mm256_or_si256(_mm256_add_epi64(a,a),_mm256_srli_epi64::<63>(b))
}
#[inline(always)]
unsafe fn blend(a:I, mask:u8, b:I) -> I {
    let flags=_mm256_and_si256(_mm256_set1_epi64x(mask as i64),_mm256_set_epi64x(8,4,2,1));
    _mm256_blendv_epi8(b,a,_mm256_cmpeq_epi64(flags,_mm256_setzero_si256()))
}
#[inline(always)]
unsafe fn rotate(mask:u8, v:I, zero:I) -> I {
    // The allocation plan only marks odd lanes as upper halves.
    debug_assert_eq!(mask & 0x55,0);
    blend(zero,mask,_mm256_slli_si256::<8>(v))
}
#[inline(always)]
unsafe fn pop(v:I) -> I {
    let a:[u64;4]=std::mem::transmute(v);
    std::mem::transmute(a.map(|x|x.count_ones() as u64))
}
""",
)
splice("        // Bytes to ids,", "        let mut o = 0;", "")
splice(
    "            let mut i = 0;\n            while i < lw",
    "            o += lw",
    """            for i in 0..lw {
                *d.add(PAD+i) = lut.0[*raw[w].add(i) as usize] as u16;
            }
""",
)
splice(
    "                // Bytes past the end",
    "                *rowp.add(self.z)",
    """                let mut tail = [0u8;64];
                let mut ptr = self.raw[w].add(64*b);
                if r < 64 {
                    std::ptr::copy_nonoverlapping(ptr,tail.as_mut_ptr(),r);
                    ptr = tail.as_ptr();
                }
                let lo = _mm256_loadu_si256(ptr.cast());
                let hi = _mm256_loadu_si256(ptr.add(32).cast());
                let rowp = pw.add(b*rows);
                for a in 0..self.alpha {
                    let ch = self.symv[a];
                    let low = _mm256_movemask_epi8(_mm256_cmpeq_epi8(lo,ch)) as u32;
                    let high = _mm256_movemask_epi8(_mm256_cmpeq_epi8(hi,ch)) as u32;
                    *rowp.add(a) = (low as u64 | ((high as u64)<<32)) & km;
                }
""",
)
for old, new in [
    ("_mm512_maskz_alignr_epi64::<7>", "rotate"),
    ("_mm512_mask_mov_epi64", "blend"),
    ("_mm512_shldi_epi64::<1>", "shift"),
    ("_mm512_popcnt_epi64", "pop"),
    ("_mm512_set1_epi64", "_mm256_set1_epi64x"),
    ("_mm512_", "_mm256_"),
    ("si512", "si256"),
    ("d.add(8 *", "d.add(W *"),
    ("__mmask8", "u8"),
]:
    source = source.replace(old, new)
print(source)
