import FormLang.Architecture.ServicePlatformExitSafe

namespace FormLang.Architecture.ServicePlatformExitClean
open Backend.X64 BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte readback)
open Scrub.Low (first outside stack)

variable {m : Bytes} {irq u a b : XSt} {k : Nat}

/-- The terminal reload preserves all 1024 cleared words of A's arena. -/
theorem words (mem : irq.m.mem = word m) (rd : BootExitToReset.Ready false irq u)
    (eff : Scrub.Low.Result .a u a) (br : ServiceDispatch.Branch false a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    ∀ j, j < 1024 → z.m.mem (0x107000 + 8*j) = 0 := by
  clear mem rd -- Only the scrub and dispatch effects are needed for cleared words.
  intro z j hj
  have h : privateByte .a (0x107000 + 8*j) := by
    change 0x107000 ≤ _ ∧ _ < 0x109000
    omega
  refine (br.payload .a _ h).trans ?_
  rw [show 0x107000 + 8*j = 8*(first .a+j) by simp [first, root]; omega]
  exact eff.clear j hj

/-- At terminal reload A reads as zero and B retains its interrupt-entry bytes. -/
theorem clean (mem : irq.m.mem = word m) (rd : BootExitToReset.Ready false irq u)
    (eff : Scrub.Low.Result .a u a) (br : ServiceDispatch.Branch false a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    (∀ j, privateByte .a j → byte z j = 0) ∧
    (∀ j, privateByte .b j → byte z j = m j) := by
  intro z
  constructor
  · intro j hj
    change 0x107000 ≤ j ∧ j < 0x109000 at hj
    have h := words mem rd eff br ((j - 0x107000)/8) (by omega)
    rw [show 0x107000 + 8*((j - 0x107000)/8) = j - j%8 by omega] at h
    unfold byte
    rw [h, Nat.zero_div, Nat.zero_mod]
    rfl
  · intro j hj
    apply readback
    have h : privateByte .b (j - j%8) := by
      simp [privateByte, root] at hj ⊢
      omega
    refine (br.payload .b _ h).trans ((eff.frame _ ?_ ?_).trans
      ((rd.payload .b _ h).1.trans (congrFun mem _)))
    · simp [privateByte, root, outside, stack] at h ⊢
      omega
    · intro i hi
      simp [privateByte, root, first] at h ⊢
      omega

#print axioms words
#print axioms clean
end FormLang.Architecture.ServicePlatformExitClean
