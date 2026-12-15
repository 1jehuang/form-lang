import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeExitFetch
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

def fetch (pc : Nat) (x : XSt) (m : Bytes) : Option (Guest.Exit.Op × Nat × Bytes) := do
  guard (x.m.cpl = 3)
  let (bs,b) ← ServicePlatformShimFetch.window x.m.cr3 pc m 5
  let (i,n) ← Guest.Exit.decode (bs.map UInt8.ofNat)
  return (i,n,b)

private theorem atOffset (image : ByteArray) (lo hi j : Nat)
    (h : j < (image.extract lo hi).data.toList.length) :
    image[lo+j]?.getD 0 = (image.extract lo hi).data.toList[j] := by
  have b : j < (image.extract lo hi).size := by rw [Array.length_toList] at h; exact h
  rw [getElem?_pos image _ (ByteArray.getElem_extract_aux b), ← ByteArray.getElem_extract b]
  rfl

private theorem prefixBytes {m : Bytes} (image : ByteArray)
    (text : ∀ a, 0x200000 ≤ a → a < 0x2001c2 → m a = image[0x19000+(a-0x200000)]?.getD 0)
    (eq : (image.extract 0x19039 0x19044).data.toList = Guest.Exit.tail)
    (d n : Nat) (fit : n ≤ 5) (bound : d + n ≤ 11) :
    (ServiceLoader.block m (0x200039+d) 5).take n = (Guest.Exit.tail.drop d).take n := by
  have len : (image.extract 0x19039 0x19044).data.toList.length = 11 := by rw [eq]; rfl
  rw [← eq]
  apply List.ext_getElem
  · simp only [List.length_take, ServiceLoader.block, List.length_ofFn, List.length_drop, len]
    omega
  intro j hj _
  rw [List.length_take] at hj
  simp only [List.getElem_take, ServiceLoader.block, List.getElem_ofFn, List.getElem_drop]
  rw [text _ (by omega) (by omega), show 0x19000 + (0x200039+d+j-0x200000) =
    0x19039 + (d+j) by omega]
  exact atOffset image _ _ _ _

theorem sites_at {x : XSt} {m : Bytes} (t : Sys.KBootPages.Tenant)
    (rootEq : x.m.cr3 = Sys.KBootPages.root t * 4096)
    (cpl : x.m.cpl = 3) (tables : ServicePlatformUserTables.Tables m)
    (marks : ServicePlatformInvokeMarks.Marked m t) (text : ServicePlatformInvokeText.Text m) :
    fetch 0x200039 x m = some (.store 0 0,4,m) ∧
    fetch 0x20003d x m = some (.store 2 8,5,m) ∧
    fetch 0x200042 x m = some (.interrupt 129,2,m) := by
  have prefixEq := prefixBytes staged text (eq_of_beq Backend.X64StagedPolicy.staged_exit)
  have win := ServicePlatformShimFetch.window_text t tables marks.text 5
  simp only [fetch,cpl,guard,↓reduceIte,pure,Option.bind_eq_bind,Option.bind_some,rootEq,
    win 0x200039 (by decide) (by decide), win 0x20003d (by decide) (by decide),
    win 0x200042 (by decide) (by decide), List.map_map, Function.comp_def,
    UInt8.ofNat_toNat]
  refine ⟨?_,?_,?_⟩
  · rw [← List.take_append_drop 4 (ServiceLoader.block m 0x200039 5),
      prefixEq 0 4 (by decide) (by decide)]; rfl
  · rw [← List.take_append_drop 5 (ServiceLoader.block m 0x20003d 5),
      prefixEq 4 5 (by decide) (by decide)]; rfl
  · rw [← List.take_append_drop 2 (ServiceLoader.block m 0x200042 5),
      prefixEq 9 2 (by decide) (by decide)]; rfl

theorem sites {x : XSt} {m : Bytes} (root : x.m.cr3 = Sys.KBootPages.root .a * 4096)
    (cpl : x.m.cpl = 3) (tables : ServicePlatformUserTables.Tables m)
    (marks : ServicePlatformInvokeMarks.Marked m) (text : ServicePlatformInvokeText.Text m) :
    fetch 0x200039 x m = some (.store 0 0,4,m) ∧
    fetch 0x20003d x m = some (.store 2 8,5,m) ∧
    fetch 0x200042 x m = some (.interrupt 129,2,m) :=
  sites_at .a root cpl tables marks text

#print axioms sites_at
#print axioms sites
end FormLang.Architecture.ServicePlatformInvokeExitFetch
