import FormLang.Experiments.SimdPairSum

namespace FormLang.X86PairSum
open FormLang.SimdPairSum

/-! A restricted whole-routine recognizer, **not** an instruction-level refinement
of x86. The trusted interpretation is SysV x86-64, SSE2, an ordinary readable
slice of RSI words at RDI and normal return. Review offsets against symbolic
labels in `pilot/x86/native/src/leaf.S`. Loads count only input data accesses.
`movhlps` moves the upper lane to the low lane for the final horizontal sum. -/
def certifiedBytes : List UInt8 := [
  0x66,0x0f,0xef,0xc0, 0x48,0x89,0xf1, 0x48,0xd1,0xe9, 0x74,0x11, -- zero; pairs=n/2; jz 29
  0xf3,0x0f,0x6f,0x0f, 0x66,0x0f,0xd4,0xc1, -- offset 12: movdqu; paddq
  0x48,0x83,0xc7,0x10, 0x48,0xff,0xc9, 0x75,0xef, -- advance; dec; jnz 12
  0x0f,0x12,0xc8, 0x66,0x0f,0xd4,0xc1, 0x66,0x48,0x0f,0x7e,0xc0, -- offset 29: reduce into rax
  0x40,0xf6,0xc6,0x01, 0x74,0x03, 0x48,0x03,0x07, 0xc3] -- odd tail or jump to ret

def interpret (bs : List UInt8) (xs : List UInt64) : Option Run :=
  if bs = certifiedBytes then some (simd 0 0 xs) else none

theorem linked (bs : List UInt8) (hb : bs = certifiedBytes) (xs : List UInt64) :
    ∃ r, interpret bs xs = some r ∧ r.value = xs.foldl (·+·) 0 ∧
      words r.loads = xs.length ∧ r.loads.length = xs.length / 2 + xs.length % 2 := by
  refine ⟨simd 0 0 xs, by simp [interpret, hb], ?_⟩
  exact simd_exact xs 0 0

abbrev iface := SimdPairSum.iface
def checked : Fn iface .full := certified .pairSum

/-- No trace whose input loads each fetch at most two words can cover the
slice with fewer loads. This metric deliberately excludes other instructions. -/
theorem loads_optimal (xs : List UInt64) (other : List Load) (h : xs.length ≤ words other) :
    (simd 0 0 xs).loads.length ≤ other.length := by
  rw [(simd_exact xs 0 0).2.2]
  exact pack_lower other xs.length h

end FormLang.X86PairSum
