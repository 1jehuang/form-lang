import FormLang.Architecture.ServicePlatformInvokePost

namespace FormLang.Architecture.ServicePlatformInvokeMerge
open BootByteWalk ServicePlatformInvokePost Sys.KBootPages ServicePlatformUserTables Backend.X64
open ServicePlatformDma (inside outside)

private theorem byteOfRead {a b : Bytes} {p len i : Nat}
    (eq : readLE a p len = readLE b p len) (lo : p ≤ i) (hi : i < p + len) : a i = b i := by
  induction len generalizing p with
  | zero => omega
  | succ len ih =>
    rw [readLE, readLE] at eq
    have := (a p).toNat_lt
    have := (b p).toNat_lt
    by_cases h : i = p
    · subst i
      apply UInt8.toNat_inj.mp
      omega
    · exact ih (p := p+1) (by omega) (by omega) (by omega)

private theorem publish (b dev : Bytes) : ServicePlatformInvokePost.post (ServicePlatformDma.merge b dev) =
    ServicePlatformDma.merge (ServicePlatformInvokePost.post b) dev := by
  funext i
  by_cases r : ServicePlatform.reserved i
  · rw [inside _ _ i r]
    by_cases tag : i = 0x106008
    · subst i
      rw [marked, marked]
      exact congrArg (fun x : UInt8 => UInt8.ofNat (X86.setD x.toNat)) (inside b dev _ r)
    by_cases sep : i < 0x107000 ∨ 0x107010 ≤ i
    · rw [off _ _ tag sep, off _ _ tag sep, inside _ _ i r]
    have base : Placement.dataPA .a = 0x107000 := rfl
    obtain ⟨x,y⟩ := words (ServicePlatformDma.merge b dev)
    obtain ⟨u,v⟩ := words b
    rw [base] at x y u v
    by_cases low : i < 0x107008
    · exact byteOfRead (x.trans u.symm) (by omega) low
    · exact byteOfRead (y.trans v.symm) (by omega) (by omega)
  · rw [outside _ _ i r, ← outside b dev i r]
    unfold ServicePlatform.reserved at r
    exact off _ _ (by omega) (by omega)

theorem merge {m n a b dev : BootByteWalk.Bytes} (eq : m = ServicePlatformDma.merge n dev)
    (one : ServicePlatformInvokeStep.Keeps m a) (two : ServicePlatformInvokeStep.Keeps n b)
    (slots : ∀ j, j < 6 → word a (0x108ff8 - 8*(j+1)) = word b (0x108ff8 - 8*(j+1))) :
    a = ServicePlatformDma.merge b dev ∧ ServicePlatformInvokePost.post a =
      ServicePlatformDma.merge (ServicePlatformInvokePost.post b) dev := by
  subst m
  suffices h : a = ServicePlatformDma.merge b dev from
    ⟨h, (congrArg ServicePlatformInvokePost.post h).trans (publish b dev)⟩
  funext i
  by_cases sep : i < 0x108fc8 ∨ 0x108ff8 ≤ i
  · rw [one i sep]
    by_cases r : ServicePlatform.reserved i
    · rw [inside _ _ i r, inside _ _ i r, two i sep]
    · rw [outside _ _ i r, outside _ _ i r]
  · rw [inside _ _ i (by unfold ServicePlatform.reserved; omega)]
    exact byteOfRead (slots ((0x108ff7-i)/8) (by omega)) (by omega) (by omega)

#print axioms merge
end FormLang.Architecture.ServicePlatformInvokeMerge
