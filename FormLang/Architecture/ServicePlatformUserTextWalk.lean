import FormLang.Architecture.ServiceSupervisor

namespace FormLang.Architecture.ServicePlatformUserTextWalk
open Sys.KBootPages BootByteWalk

/-- Four accessed-bit writes of a fresh user walk. -/
def postAt (m : Bytes) (t : Tenant) (i : Nat) : Bytes :=
  let b := root t * 4096
  access (access (access (access m b) (b+4096)) (b+8192+8)) (b+12288+8*i)

/-- Accessed-bit writes for the shared text page. -/
def post (m : Bytes) (t : Tenant) : Bytes :=
  let b := root t * 4096
  access (access (access (access m b) (b+4096)) (b+8192+8)) (b+12288)

theorem text_index (m : Bytes) (t : Tenant) : postAt m t 0 = post m t := rfl

private theorem above (m : Bytes) (a p n : Nat) (lt : p < a) :
    readLE (access m p) a n = readLE m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE,readLE.eq_2 m a n,ih _ (by omega)]
    simp [access,mark,show a ≠ p by omega]

open X86.Ni in
private theorem walkAt {m : Bytes} (t : Tenant) (i v : Nat)
    (leaf : i = 0 ∨ i = slot t ∨ i = 4)
    (lo : 0x200000 + i*4096 ≤ v) (hi : v < 0x200000 + i*4096 + 4096)
    (tab : ∀ l, l < 4 → ∀ i, i < 512 →
      X86.Ni.Same (word m ((root t + l) * 4096 + 8*i)) (expected t l i)) :
    walkBytes v 3 (root t * 4096) true true false m =
      (some ⟨if i = 0 then 0x200000 else (root t + (if i = 4 then 5 else 4))*4096,
        decide (i ≠ 0),true,false,root t*4096+12288+8*i,decide (i ≠ 0),0⟩,4,postAt m t i) := by
  have bound : i < 512 := by
    rcases leaf with rfl | rfl | rfl <;> cases t <;> decide
  let b := root t * 4096
  have entry (l i : Nat) (hl : l < 4) (hi : i < 512) :
      X86.Ni.Same (word m (b + l*4096 + 8*i)) (expected t l i) := by
    simpa only [b,Nat.add_mul] using tab l hl i hi
  have a : X86.Ni.Same (word m b) (expected t 0 0) := by
    simpa only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero] using entry 0 0 (by decide) (by decide)
  have c : X86.Ni.Same (word (access m b) (b+4096)) (expected t 1 0) := by
    rw [word,above _ _ _ _ (by omega)]
    exact entry 1 0 (by decide) (by decide)
  have d : X86.Ni.Same (word (access (access m b) (b+4096)) (b+8192+8)) (expected t 2 1) := by
    rw [word,above _ _ _ _ (by omega),above _ _ _ _ (by omega)]
    exact entry 2 1 (by decide) (by decide)
  have e : X86.Ni.Same (word (access (access (access m b) (b+4096)) (b+8192+8)) (b+12288+8*i))
      (expected t 3 i) := by
    rw [word,above _ _ _ _ (by omega),above _ _ _ _ (by omega),above _ _ _ _ (by omega)]
    exact entry 3 i (by decide) bound
  have i3 : X86.idx v 3 = 0 := by unfold X86.idx; omega
  have i2 : X86.idx v 2 = 0 := by unfold X86.idx; omega
  have i1 : X86.idx v 1 = 1 := by unfold X86.idx; omega
  have i0 : X86.idx v 0 = i := by unfold X86.idx; omega
  change walkBytes v 3 b _ _ _ _ = _
  simp only [walkBytes,i3,i2,i1,i0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
    same_present a,same_w a,same_u a,same_xd a,same_nb a,
    same_present c,same_w c,same_u c,same_xd c,same_nb c,same_ps c,
    same_present d,same_w d,same_u d,same_xd d,same_nb d,same_ps d,
    same_present e,same_w e,same_u e,same_xd e,same_nb e,same_pk e,same_g e,
    show X86.nextBase (expected t 0 0) = b+4096 by unfold b; cases t <;> decide,
    show X86.nextBase (expected t 1 0) = b+8192 by unfold b; cases t <;> decide,
    show X86.nextBase (expected t 2 1) = b+12288 by unfold b; cases t <;> decide]
  rcases leaf with rfl | rfl | rfl <;> cases t <;> rfl

open X86.Ni in
theorem walk {m : Bytes} (t : Tenant) (v : Nat) (lo : 0x200000 ≤ v) (hi : v < 0x201000)
    (tab : ∀ l, l < 4 → ∀ i, i < 512 →
      X86.Ni.Same (word m ((root t + l) * 4096 + 8*i)) (expected t l i)) :
    walkBytes v 3 (root t * 4096) true true false m =
      (some ⟨0x200000,false,true,false,root t * 4096 + 12288,false,0⟩,4,post m t) := by
  exact walkAt t 0 v (.inl rfl) lo hi tab

/-- A fresh translation of the tenant's private data or stack page. -/
theorem private_walk {m : Bytes} (t : Tenant) (i v : Nat)
    (leaf : i = slot t ∨ i = 4)
    (lo : 0x200000 + i*4096 ≤ v) (hi : v < 0x200000 + i*4096 + 4096)
    (tab : ∀ l, l < 4 → ∀ i, i < 512 →
      X86.Ni.Same (word m ((root t + l) * 4096 + 8*i)) (expected t l i)) :
    walkBytes v 3 (root t * 4096) true true false m =
      (some ⟨(root t + (if i = 4 then 5 else 4))*4096,true,true,false,
        root t*4096+12288+8*i,true,0⟩,4,postAt m t i) := by
  have nz : i ≠ 0 := by rcases leaf with rfl | rfl <;> cases t <;> decide
  simpa only [ite_eq_right nz, decide_eq_true nz] using walkAt t i v (.inr leaf) lo hi tab

theorem text (m : Bytes) (t : Tenant) (a : Nat) (lo : 0x200000 ≤ a) : post m t a = m a := by
  have bound : root t * 4096 + 12288 < 0x200000 := by cases t <;> decide
  simp only [post,access,mark,ite_eq_right (show a ≠ root t * 4096 + 12288 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 8192 + 8 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 4096 by omega),ite_eq_right (show a ≠ root t * 4096 by omega)]

end FormLang.Architecture.ServicePlatformUserTextWalk
