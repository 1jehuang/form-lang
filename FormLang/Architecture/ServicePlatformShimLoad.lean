import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimLoad
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimLive (Live data dataAt)

def readAt (t : Tenant) (x : XSt) (m : Bytes) (r j : Nat) :=
  ServicePlatformFirstData.replace (x.set r (entry staged (root t + 4) j)) (dataAt t m)

theorem data_twice_at (t : Tenant) (m : Bytes) : dataAt t (dataAt t m) = dataAt t m :=
  ServicePlatformShimFixed.idem m t (slot t)

theorem load_at (t : Tenant) {x m} (h : Live x m t) (p r j : Nat) (nr : r ≠ 12) (sp : r ≠ RSP)
    (small : j < 512) :
    ServicePlatformShimStep.act p x m (.load r (8*j)) = some (p, readAt t x m r j, dataAt t m) ∧
    Live (readAt t x m r j) (dataAt t m) t := by
  obtain ⟨fetch,tables⟩ := ServicePlatformShimData.read h.tables t (8*j) h.root h.cpl h.pk
    (by omega) (by omega)
  constructor
  · rw [ServicePlatformShimStep.act,h.ptr,fetch,h.pages.own j small]
    rfl
  refine ⟨tables,ServicePlatformShimFixed.keep h.fixed (slot t),?_,?_,h.root,h.cpl,h.pk,?_,?_,rfl⟩
  · rw [← h.text]
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact ServicePlatformShimData.off m t _ (.inr (Nat.le_trans (by cases t <;> decide :
      root t * 4096 + 16384 ≤ 0x200000) (Nat.le_add_right _ _)))
  · apply h.pages.keep
    intro u a hu lo _
    refine ServicePlatformShimData.off m t a (.inr (Nat.le_trans ?_ lo))
    cases u <;> cases t <;> first | decide | simp at hu
  · simpa [readAt,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd,nr,Ne.symm nr] using h.ptr
  · simpa [readAt,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd,sp,Ne.symm sp] using h.sp

def read (x : XSt) (m : Bytes) (r j : Nat) := readAt .a x m r j

theorem data_twice (m : Bytes) : data (data m) = data m := data_twice_at .a m

theorem load {x m} (h : Live x m) (p r j : Nat) (nr : r ≠ 12) (sp : r ≠ RSP)
    (small : j < 512) :
    ServicePlatformShimStep.act p x m (.load r (8*j)) = some (p, read x m r j, data m) ∧
    Live (read x m r j) (data m) :=
  load_at .a h p r j nr sp small

#print axioms data_twice_at
#print axioms load_at
#print axioms data_twice
#print axioms load
end FormLang.Architecture.ServicePlatformShimLoad
