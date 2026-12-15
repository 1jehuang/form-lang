import FormLang.Architecture.ServicePlatformShimFetch

namespace FormLang.Architecture.ServicePlatformInvokeFast
open BootByteWalk

/-- Only the four entries traversed for tenant A's text page. -/
private abbrev Ready (m : Bytes) : Prop :=
  word m 0x103000 = 0x104027 ∧ word m 0x104000 = 0x105027 ∧
  (word m 0x105008 = 0x106027 ∨ word m 0x105008 = 0x106067) ∧
  word m 0x106000 = 0x200025

def window (cr3 pc : Nat) (m : Bytes) (k : Nat) : Option (List Nat × Bytes) :=
  if cr3 = 0x103000 ∧ 0x200000 ≤ pc ∧ pc + k ≤ 0x201000 ∧ Ready m then
    some ((ServiceLoader.block m pc k).map UInt8.toNat, m)
  else ServicePlatformShimFetch.window cr3 pc m k

private theorem fixed {m : Bytes} {p : Nat} (h : X86.aBit (word m p)) : access m p = m := by
  have low : X86.aBit (m p).toNat := by
    rw [word, readLE] at h
    simp only [X86.aBit, decide_eq_true_eq] at h ⊢
    omega
  funext j
  by_cases e : j = p <;> simp [access, mark, e, X86.setA, low]

private theorem read {m : Bytes} (h : Ready m) (v : Nat)
    (lo : 0x200000 ≤ v) (hi : v < 0x201000) :
    ServicePlatformUserFetch.read 0x103000 v m = some (m v, m) := by
  obtain ⟨a,b,c,d⟩ := h
  have fa := fixed (m := m) (p := 0x103000) (by rw [a]; decide)
  have fb := fixed (m := m) (p := 0x104000) (by rw [b]; decide)
  have fc := fixed (m := m) (p := 0x105008) (by rcases c with c|c <;> rw [c] <;> decide)
  have fd := fixed (m := m) (p := 0x106000) (by rw [d]; decide)
  have i3 : X86.idx v 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx v 2 = 0 := by unfold X86.idx; omega
  have i1 : X86.idx v 1 = 1 := by unfold X86.idx; omega
  have i0 : X86.idx v 0 = 0 := by unfold X86.idx; omega
  have w : walkBytes v 3 0x103000 true true false m =
      (some ⟨0x200000,false,true,false,0x106000,false,0⟩,4,m) := by
    rcases c with c|c <;>
      simp only [walkBytes,i3,i2,i1,i0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        a,b,c,d,fa,fb,fc,fd,
        show X86.nextBase 0x104027 = 0x104000 by decide,
        show X86.nextBase 0x105027 + 8 = 0x105008 by decide,
        show X86.nextBase 0x106027 = 0x106000 by decide,
        show X86.nextBase 0x106067 = 0x106000 by decide] <;> rfl
  rw [ServicePlatformUserFetch.read,w]
  change some (m (0x200000 + v % 4096), m) = _
  rw [show 0x200000 + v % 4096 = v by omega]

private theorem direct {m : Bytes} (h : Ready m) (k pc : Nat)
    (lo : 0x200000 ≤ pc) (hi : pc + k ≤ 0x201000) :
    ServicePlatformShimFetch.window 0x103000 pc m k =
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
    obtain ⟨rfl, lo, hi, ready⟩ := h
    exact (direct ready k pc lo hi).symm
  · rfl

#print axioms window_eq
end FormLang.Architecture.ServicePlatformInvokeFast
