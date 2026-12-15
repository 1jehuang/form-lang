import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeExitData
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables
open ServicePlatformInvokeMarks (Marked)
open ServicePlatformUserTextWalk (private_walk postAt text_index)

/-- The preceding payload read accessed the data leaf but need not have dirtied it. -/
def tagged (m : Bytes) := BootByteWalk.dirty m (0x106000 + 8)

theorem write {x : XSt} {m : Bytes} (rootEq : x.m.cr3 = root .a * 4096)
    (user : x.m.cpl = 3) (pk : x.m.pkru = 0) (tables : Tables m) (marks : Marked m)
    (d r : Nat) (small : d < 4096) (al : d%8 = 0) :
    ServicePlatformShimStack.push x.m (Placement.dataVA .a + d) r m =
      some (ServicePlatformFirstWrites.put (tagged m) (Placement.dataPA .a + d) r) := by
  have walk := private_walk .a (slot .a) (Placement.dataVA .a+d) (.inl rfl)
    (Nat.le_add_right _ _) (Nat.add_lt_add_left small _) (tables .a)
  have align : (Placement.dataVA .a+d)%8 = 0 := by unfold Placement.dataVA; omega
  have offset : (Placement.dataVA .a+d)%4096 = d := by
    rw [Nat.add_mod, show Placement.dataVA .a % 4096 = 0 by decide, Nat.zero_add,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small]
  have ok : X86.allowed x.m true true true 0 = true := by simp [X86.allowed, user, pk]
  have fixed : postAt m .a (slot .a) = m := marks.data
  simp [ServicePlatformShimStack.push, guard, user, align, rootEq, walk, ok, offset, fixed,
    show slot .a ≠ 4 by decide]
  rfl

theorem tables {m : Bytes} (h : Tables m) : Tables (tagged m) :=
  ServicePlatformShimMark.dirty h _ (by decide)

theorem off (m : Bytes) (a : Nat) (ne : a ≠ 0x106008) : tagged m a = m a :=
  ite_eq_right ne

theorem idem (m : Bytes) : tagged (tagged m) = tagged m := by
  funext a
  by_cases h : a = 0x106008
  · subst a
    apply UInt8.toNat_inj.mp
    simp only [tagged, dirty, mark, ite_true, UInt8.toNat_ofNat', X86.setD, X86.dBit,
      decide_eq_true_eq]
    (repeat' split) <;> omega
  · exact off _ a h

private theorem access_tag (m : Bytes) (p : Nat) : access (tagged m) p = tagged (access m p) := by
  funext a
  by_cases h : a = 0x106008
  · subst a
    by_cases eq : p = 0x106008
    · subst p
      have da (x : UInt8) : (UInt8.ofNat (X86.setD x.toNat)).toNat = X86.setD x.toNat := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt]
        simp only [X86.setD, X86.dBit, decide_eq_true_eq]
        have := x.toNat_lt
        split <;> omega
      have aa (x : UInt8) : (UInt8.ofNat (X86.setA x.toNat)).toNat = X86.setA x.toNat := by
        rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt]
        simp only [X86.setA, X86.aBit, decide_eq_true_eq]
        have := x.toNat_lt
        split <;> omega
      simp only [tagged, Nat.reduceAdd, dirty, access, mark, ite_true, da, aa]
      apply congrArg UInt8.ofNat
      simp only [X86.setD, X86.dBit, X86.setA, X86.aBit, decide_eq_true_eq]
      (repeat' split) <;> omega
    · simp [tagged, dirty, access, mark, Ne.symm eq]
  · rw [off _ a h]
    by_cases eq : a = p
    · subst p; simp [access, mark, off _ a h]
    · simp [access, mark, eq, off _ a h]

private theorem walk_tag (m : Bytes) (i : Nat) : postAt (tagged m) .a i = tagged (postAt m .a i) := by
  simp only [postAt, access_tag]

theorem marked {m : Bytes} (h : Marked m) : Marked (tagged m) := by
  constructor
  · rw [← text_index, walk_tag, text_index, h.text]
  · unfold ServicePlatformShimData.post
    rw [walk_tag, show postAt m .a (slot .a) = m from h.data]
  · rw [walk_tag, h.stack]
  · have fixed := h.tagged
    unfold ServicePlatformShimStack.tagged at fixed ⊢
    rw [h.stack] at fixed
    rw [walk_tag, h.stack]
    funext a
    by_cases eq : a = 0x106008
    · subst a; rfl
    · rw [off _ a eq, ← congrFun fixed a]
      change dirty (tagged m) 0x106020 a = dirty m 0x106020 a
      by_cases e : a = 0x106020
      · subst a; simp [dirty, mark, off _ 0x106020 (by decide)]
      · simp [dirty, mark, e, off _ a eq]

end FormLang.Architecture.ServicePlatformInvokeExitData
