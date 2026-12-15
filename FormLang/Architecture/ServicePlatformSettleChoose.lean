import FormLang.Architecture.ServicePlatformSettleABI
import FormLang.Architecture.ServicePlatformInitReset

namespace FormLang.Architecture.ServicePlatformSettleChoose
open Backend.X64 ServicePlatformSettleABI Sys.KBootQuota
open ServicePlatformInitReset (ledger)

theorem frame (i : Bool) (x : XSt) : Frame i x (choose i x) := by
  intro a ha _
  exact ite_eq_right (show a ≠ 0x4001e0 by omega)

private theorem project (i : Bool) (x : XSt) (j : Nat) :
    (choose i x).m.mem (8*j) = Sys.KBootQuota.select (ledger x) i j := by
  have cur : 0x4001e0 = 8*(base + Sys.Kernel.CUR) := rfl
  have val : 64 + 4*i.toNat = Sys.Kernel.rec (idOf i).val := by cases i <;> rfl
  simp only [choose, Dispatch.Low.put, Dispatch.Low.touch, X86.upd, cur, val,
    Sys.KBootQuota.select, Isa.upd, ledger, Nat.mul_right_inj (by decide : 8 ≠ 0)]

theorem chosen {i : Bool} {x : XSt} (sp : x.r RSP = slot i + 8)
    (hot : ServicePlatformSettleWarm.All x) (job : x.r 3 = BootPair.token i)
    (a : x.r 0 = 0) (c : x.r 1 = 0)
    (small : ∀ r ∈ [5,8,9,10,11,12], x.r r < 2^64)
    (fits : Quota.Low.Fits (ledger x)) (paid : Sys.KBootQuota.Held (ledger x) i 1 false) :
    State i (choose i x) (Sys.KBootQuota.select (ledger x) i) := by
  refine ⟨sp, hot.move ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, fun j _ => project i x j,
    ?_, project i x _, ?_⟩
  · intro r q h h2 h6 h7
    change x.r q < _
    have bound : x.r 3 < 2^64 := by rw [job]; cases i <;> decide
    unfold homeO at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      first | contradiction | (subst q; first | contradiction | exact bound | exact small _ (by decide) | rw [a]; decide | rw [c]; decide)
  · intro j hj
    simp only [Sys.KBootQuota.select, Isa.upd]
    split
    · cases i <;> decide
    exact fits j hj
  · have ne : Sys.KBootQuota.saved i ≠ base + Sys.Kernel.CUR := by cases i <;> decide
    rw [Sys.KBootQuota.select, Isa.upd, ite_eq_right ne, paid.1]
    decide

#print axioms chosen
#print axioms frame
end FormLang.Architecture.ServicePlatformSettleChoose
