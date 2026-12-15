import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeExitData
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables
open ServicePlatformInvokeMarks (Marked)
open ServicePlatformUserTextWalk (private_walk postAt text_index)

def leaf (t : Tenant) := (root t + 3)*4096 + 8*slot t

/-- The preceding payload read accessed the data leaf but need not have dirtied it. -/
def taggedAt (t : Tenant) (m : Bytes) := BootByteWalk.dirty m (leaf t)

theorem write_at (t : Tenant) {x : XSt} {m : Bytes} (rootEq : x.m.cr3 = root t * 4096)
    (user : x.m.cpl = 3) (pk : x.m.pkru = 0) (tables : Tables m) (marks : Marked m t)
    (d r : Nat) (small : d < 4096) (al : d%8 = 0) :
    ServicePlatformShimStack.push x.m (Placement.dataVA t + d) r m =
      some (ServicePlatformFirstWrites.put (taggedAt t m) (Placement.dataPA t + d) r) := by
  have walk := private_walk t (slot t) (Placement.dataVA t+d) (.inl rfl)
    (Nat.le_add_right _ _) (Nat.add_lt_add_left small _) (tables t)
  have align : (Placement.dataVA t+d)%8 = 0 := by unfold Placement.dataVA; omega
  have offset : (Placement.dataVA t+d)%4096 = d := by
    rw [Nat.add_mod, show Placement.dataVA t % 4096 = 0 by cases t <;> decide, Nat.zero_add,
      Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small]
  have ok : X86.allowed x.m true true true 0 = true := by simp [X86.allowed, user, pk]
  have fixed : postAt m t (slot t) = m := marks.data
  simp [ServicePlatformShimStack.push, guard, user, align, rootEq, walk, ok, offset, fixed,
    show slot t ≠ 4 by cases t <;> decide]
  unfold taggedAt leaf Placement.dataPA
  rw [Nat.add_mul (root t) 3]

theorem tables_at (t : Tenant) {m : Bytes} (h : Tables m) : Tables (taggedAt t m) :=
  ServicePlatformShimMark.dirty h _ (by cases t <;> decide)

theorem off_at (t : Tenant) (m : Bytes) (a : Nat) (ne : a ≠ leaf t) : taggedAt t m a = m a :=
  ite_eq_right ne

theorem idem_at (t : Tenant) (m : Bytes) : taggedAt t (taggedAt t m) = taggedAt t m := by
  funext a
  by_cases h : a = leaf t
  · subst a
    simp only [taggedAt, dirty, mark, ite_true]
    generalize m (leaf t) = x
    revert x
    decide +kernel
  · exact off_at t _ a h

private theorem access_tag (t : Tenant) (m : Bytes) (p : Nat) :
    access (taggedAt t m) p = taggedAt t (access m p) := by
  funext a
  by_cases h : a = leaf t
  · subst a
    by_cases e : p = leaf t
    · subst p
      simp only [taggedAt, dirty, access, mark, ite_true]
      generalize m (leaf t) = x
      revert x
      decide +kernel
    · simp [taggedAt, dirty, access, mark, Ne.symm e]
  · by_cases e : a = p
    · subst p; simp [taggedAt, dirty, access, mark, h]
    · simp [taggedAt, dirty, access, mark, h, e]

private theorem walk_tag (t : Tenant) (m : Bytes) (i : Nat) :
    postAt (taggedAt t m) t i = taggedAt t (postAt m t i) := by
  simp only [postAt, access_tag]

private theorem dirty_tag (t : Tenant) (m : Bytes) (p : Nat) :
    dirty (taggedAt t m) p = taggedAt t (dirty m p) := by
  funext a
  by_cases h : a = leaf t
  · subst a
    by_cases e : p = leaf t
    · subst p; rfl
    · simp [taggedAt, dirty, mark, Ne.symm e]
  · by_cases e : a = p
    · subst p; simp [taggedAt, dirty, mark, h]
    · simp [taggedAt, dirty, mark, h, e]

theorem marked_at (t : Tenant) {m : Bytes} (h : Marked m t) : Marked (taggedAt t m) t := by
  constructor
  · rw [← text_index, walk_tag, text_index, h.text]
  · unfold ServicePlatformShimData.post
    rw [walk_tag, show postAt m t (slot t) = m from h.data]
  · rw [walk_tag, h.stack]
  · unfold ServicePlatformShimStack.tagged
    rw [walk_tag, dirty_tag]
    exact congrArg (taggedAt t) h.tagged

def tagged (m : Bytes) := taggedAt .a m

theorem write {x : XSt} {m : Bytes} (rootEq : x.m.cr3 = root .a * 4096)
    (user : x.m.cpl = 3) (pk : x.m.pkru = 0) (tables : Tables m) (marks : Marked m)
    (d r : Nat) (small : d < 4096) (al : d%8 = 0) :
    ServicePlatformShimStack.push x.m (Placement.dataVA .a + d) r m =
      some (ServicePlatformFirstWrites.put (tagged m) (Placement.dataPA .a + d) r) :=
  write_at .a rootEq user pk tables marks d r small al

theorem tables {m : Bytes} (h : Tables m) : Tables (tagged m) := tables_at .a h

theorem off (m : Bytes) (a : Nat) (ne : a ≠ 0x106008) : tagged m a = m a :=
  off_at .a m a ne

theorem idem (m : Bytes) : tagged (tagged m) = tagged m := idem_at .a m

theorem marked {m : Bytes} (h : Marked m) : Marked (tagged m) := marked_at .a h

end FormLang.Architecture.ServicePlatformInvokeExitData
