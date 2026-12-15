import FormLang.Architecture.ServicePlatformExitSafe

namespace FormLang.Architecture.ServicePlatformExitClean
open Backend.X64 BootByteWalk Sys.KBootPages
open ServicePlatformInitBytes (byte readback)
open Scrub.Low (first outside stack)

variable {m : Bytes} {irq u a b : XSt} {k : Nat}

open Sys.KBootQuota (job)

/-- The terminal reload preserves all 1024 cleared words of the exiting tenant's arena. -/
theorem words_at (i : Bool) (eff : Scrub.Low.Result (job i) u a) (br : ServiceDispatch.Branch i a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    ∀ j, j < 1024 → z.m.mem (Placement.dataPA (job i) + 8*j) = 0 := by
  intro z j hj
  have h : privateByte (job i) (Placement.dataPA (job i) + 8*j) := by
    unfold privateByte Placement.dataPA
    omega
  refine (br.payload (job i) _ h).trans ?_
  rw [show Placement.dataPA (job i) + 8*j = 8*(first (job i)+j) by
    unfold Placement.dataPA first
    omega]
  exact eff.clear j hj

/-- At terminal reload the exiting arena reads as zero and the peer retains its interrupt-entry bytes. -/
theorem clean_at (i : Bool) (mem : irq.m.mem = word m) (rd : BootExitToReset.Ready i irq u)
    (eff : Scrub.Low.Result (job i) u a) (br : ServiceDispatch.Branch i a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    (∀ j, privateByte (job i) j → byte z j = 0) ∧
    (∀ j, privateByte (job (!i)) j → byte z j = m j) := by
  intro z
  constructor
  · intro j hj
    let base := Placement.dataPA (job i)
    unfold privateByte at hj
    have h := words_at i eff br ((j - base)/8) (by unfold base Placement.dataPA; omega)
    rw [show Placement.dataPA (job i) + 8*((j - base)/8) = j - j%8 by
      unfold base Placement.dataPA
      omega] at h
    unfold byte
    rw [h, Nat.zero_div, Nat.zero_mod]
    rfl
  · intro j hj
    apply readback
    have h : privateByte (job (!i)) (j - j%8) := by
      unfold privateByte at hj ⊢
      omega
    refine (br.payload (job (!i)) _ h).trans ((eff.frame _ ?_ ?_).trans
      ((rd.payload (job (!i)) _ h).1.trans (congrFun mem _)))
    · cases i <;> simp [job, privateByte, root, outside, stack] at h ⊢ <;> omega
    · intro n hn
      cases i <;> simp [job, privateByte, root, first] at h ⊢ <;> omega

/-- The terminal reload preserves all 1024 cleared words of A's arena. -/
theorem words (eff : Scrub.Low.Result .a u a) (br : ServiceDispatch.Branch false a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    ∀ j, j < 1024 → z.m.mem (0x107000 + 8*j) = 0 := by
  exact words_at false eff br

/-- At terminal reload A reads as zero and B retains its interrupt-entry bytes. -/
theorem clean (mem : irq.m.mem = word m) (rd : BootExitToReset.Ready false irq u)
    (eff : Scrub.Low.Result .a u a) (br : ServiceDispatch.Branch false a b k) :
    let z := BootCallSite.reload BootCallSite.service b
    (∀ j, privateByte .a j → byte z j = 0) ∧
    (∀ j, privateByte .b j → byte z j = m j) := by
  exact clean_at false mem rd eff br

#print axioms words_at
#print axioms clean_at
#print axioms words
#print axioms clean
end FormLang.Architecture.ServicePlatformExitClean
