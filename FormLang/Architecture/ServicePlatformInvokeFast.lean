import FormLang.Architecture.ServicePlatformShimFetch

namespace FormLang.Architecture.ServicePlatformInvokeFast
open BootByteWalk

/-- Only the four entries traversed for either tenant's text page. -/
private abbrev Ready (r : Nat) (m : Bytes) : Prop :=
  (r = 0x103000 ∨ r = 0x10d000) ∧
  word m r = r + 0x1027 ∧ word m (r + 0x1000) = r + 0x2027 ∧
  (word m (r + 0x2008) = r + 0x3027 ∨ word m (r + 0x2008) = r + 0x3067) ∧
  word m (r + 0x3000) = 0x200025

def window (cr3 pc : Nat) (m : Bytes) (k : Nat) : Option (List Nat × Bytes) :=
  if 0x200000 ≤ pc ∧ pc + k ≤ 0x201000 ∧ Ready cr3 m then
    some ((ServiceLoader.block m pc k).map UInt8.toNat, m)
  else ServicePlatformShimFetch.window cr3 pc m k

private theorem fixed {m : Bytes} {p : Nat} (h : X86.aBit (word m p)) : access m p = m := by
  have low : X86.aBit (m p).toNat := by
    rw [word, readLE] at h
    simp only [X86.aBit, decide_eq_true_eq] at h ⊢
    omega
  funext j
  by_cases e : j = p <;> simp [access, mark, e, X86.setA, low]

private theorem read {r : Nat} {m : Bytes} (h : Ready r m) (v : Nat)
    (lo : 0x200000 ≤ v) (hi : v < 0x201000) :
    ServicePlatformUserFetch.read r v m = some (m v, m) := by
  obtain ⟨roots,a,b,c,d⟩ := h
  have fa := fixed (m := m) (p := r) (by rw [a]; rcases roots with rfl|rfl <;> decide)
  have fb := fixed (m := m) (p := r + 0x1000) (by rw [b]; rcases roots with rfl|rfl <;> decide)
  have fc := fixed (m := m) (p := r + 0x2008) (by
    rcases c with c|c <;> rw [c] <;> rcases roots with rfl|rfl <;> decide)
  have fd := fixed (m := m) (p := r + 0x3000) (by rw [d]; decide)
  have i3 : X86.idx v 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx v 2 = 0 := by unfold X86.idx; omega
  have i1 : X86.idx v 1 = 1 := by unfold X86.idx; omega
  have i0 : X86.idx v 0 = 0 := by unfold X86.idx; omega
  have w : walkBytes v 3 r true true false m =
      (some ⟨0x200000,false,true,false,r + 0x3000,false,0⟩,4,m) := by
    rcases roots with rfl|rfl <;> rcases c with c|c <;>
      simp only [walkBytes,i3,i2,i1,i0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        a,b,c,d,fa,fb,fc,fd,
        show X86.nextBase 0x104027 = 0x104000 by decide,
        show X86.nextBase 0x105027 + 8 = 0x105008 by decide,
        show X86.nextBase 0x106027 = 0x106000 by decide,
        show X86.nextBase 0x106067 = 0x106000 by decide,
        show X86.nextBase 0x10e027 = 0x10e000 by decide,
        show X86.nextBase 0x10f027 + 8 = 0x10f008 by decide,
        show X86.nextBase 0x110027 = 0x110000 by decide,
        show X86.nextBase 0x110067 = 0x110000 by decide] <;> rfl
  rw [ServicePlatformUserFetch.read,w]
  change some (m (0x200000 + v % 4096), m) = _
  rw [show 0x200000 + v % 4096 = v by omega]

private theorem direct {r : Nat} {m : Bytes} (h : Ready r m) (k pc : Nat)
    (lo : 0x200000 ≤ pc) (hi : pc + k ≤ 0x201000) :
    ServicePlatformShimFetch.window r pc m k =
      some ((ServiceLoader.block m pc k).map UInt8.toNat, m) := by
  induction k generalizing pc with
  | zero => simp [ServicePlatformShimFetch.window, ServiceLoader.block]
  | succ k ih =>
    rw [ServicePlatformShimFetch.window, read h pc lo (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some, ih (pc + 1) (by omega) (by omega),
      ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero,
      Nat.add_right_comm pc 1, List.map_cons]
    <;> rfl

theorem window_eq (cr3 pc : Nat) (m : Bytes) (k : Nat) :
    window cr3 pc m k = ServicePlatformShimFetch.window cr3 pc m k := by
  unfold window
  split
  · next h =>
    obtain ⟨lo, hi, ready⟩ := h
    exact (direct ready k pc lo hi).symm
  · rfl

#print axioms window_eq
end FormLang.Architecture.ServicePlatformInvokeFast
