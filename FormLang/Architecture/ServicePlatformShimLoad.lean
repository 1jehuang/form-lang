import FormLang.Architecture.ServicePlatformShimLive

namespace FormLang.Architecture.ServicePlatformShimLoad
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootPages
open ServicePlatformShimLive (Live data)

def read (x : XSt) (m : Bytes) (r j : Nat) :=
  ServicePlatformFirstData.replace (x.set r (entry staged (root .a + 4) j)) (data m)

theorem data_twice (m : Bytes) : data (data m) = data m :=
  ServicePlatformShimFixed.idem m .a (slot .a)

theorem load {x m} (h : Live x m) (p r j : Nat) (nr : r ≠ 12) (sp : r ≠ RSP)
    (small : j < 512) :
    ServicePlatformShimStep.act p x m (.load r (8*j)) = some (p, read x m r j, data m) ∧
    Live (read x m r j) (data m) := by
  obtain ⟨fetch,tables⟩ := ServicePlatformShimData.read h.tables .a (8*j) h.root h.cpl h.pk
    (by omega) (by omega)
  constructor
  · rw [ServicePlatformShimStep.act,h.ptr,fetch,h.pages .a j small]
    rfl
  refine ⟨tables,ServicePlatformShimFixed.keep h.fixed (slot .a),?_,?_,h.root,h.cpl,h.pk,?_,?_,rfl⟩
  · rw [← h.text]
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact ServicePlatformShimData.off m .a _ (.inr (Nat.le_trans (by decide :
      root .a * 4096 + 16384 ≤ 0x200000) (Nat.le_add_right _ _)))
  · apply h.pages.keep
    intro u a lo _
    exact ServicePlatformShimData.off m .a a (.inr (Nat.le_trans (by cases u <;> decide) lo))
  · simpa [read,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd,nr,Ne.symm nr] using h.ptr
  · simpa [read,ServicePlatformFirstData.replace,XSt.set,XSt.r,X86.upd,sp,Ne.symm sp] using h.sp

#print axioms data_twice
#print axioms load
end FormLang.Architecture.ServicePlatformShimLoad
