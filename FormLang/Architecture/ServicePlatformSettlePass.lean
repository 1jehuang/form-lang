import FormLang.Architecture.ServicePlatformSettleBranch
import FormLang.Architecture.ServicePlatformSettleScan
import FormLang.Architecture.ServicePlatformSettleChoose
import FormLang.Architecture.ServicePlatformSettleStart
import FormLang.Architecture.ServicePlatformSettleCalls

/-! Read the base from the interrupt's job, check every cleared word,
    select the tenant and push the first nested return PC. -/
namespace FormLang.Architecture.ServicePlatformSettlePass
open Backend.X64 BootByteWalk ServicePlatformSettleABI ServicePlatformSettleStep
open ServicePlatformSettleStart (AtRet)
open ServicePlatformInitReset (ledger)
open ServicePlatformInitABI (tested)
open BootSerialReturn (S)

variable {m : Bytes} {i : Bool} {x : XSt}

def price (i : Bool) := (3 + 1024) + (if i then 5 else 3) + 5

structure First (m : Bytes) (i : Bool) (x z : XSt) (t : S) : Prop where
  path : Path m (atPC t x 0x100521) (atPC t (issue i z (finishPC i)) (finishTarget i)) (price i)
  state : State i z (Sys.KBootQuota.select (ledger x) i)
  frame : Frame i x z
  stable : Dispatch.Low.Stable x z
  job : z.r 3 = BootPair.token i
  df : z.df = false
  off : ∀ a, a ≠ 0x4001e0 → z.m.mem a = x.m.mem a

theorem first (h : AtRet m i x) (t : S) : ∃ z, First m i x z t := by
  obtain ⟨y,pre,c⟩ := ServicePlatformSettleScan.cut h.text h.job h.df h.base t
    (Nat.le_refl 1024) h.clear
  have job := (c.regs 3 (by decide) (by decide) (by decide)).trans h.job
  have sp := (c.regs RSP (by decide) (by decide) (by decide)).trans h.sp
  have small (r) (hr : r ∈ [5,8,9,10,11,12]) : y.r r < 2^64 := by
    have := h.words r hr
    simp at hr
    rw [c.regs r (by omega) (by omega) (by omega)]
    assumption
  have eq : ledger (tested y) = ledger x := by change ledger y = _; unfold ledger; rw [c.mem]
  have state : State i (choose i (tested y)) (Sys.KBootQuota.select (ledger x) i) := by
    rw [← eq]
    exact ServicePlatformSettleChoose.chosen sp (h.hot.move (y := y) c.stable) job c.acc c.count small
      (eq.symm ▸ h.fits) (eq.symm ▸ h.paid)
  have branch := ServicePlatformSettleBranch.branch h.text job c.zf t
  have call := ServicePlatformSettleCalls.finish h.text i t (tested y)
  refine ⟨_,(pre.trans branch).trans call,state,?_,c.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,job,c.df,?_⟩
  · intro a lo sep
    exact (ServicePlatformSettleChoose.frame i (tested y) a lo sep).trans (congrFun c.mem a)
  · intro a cur
    refine Eq.trans ?_ (congrFun c.mem a)
    exact ite_eq_right cur

#print axioms first
end FormLang.Architecture.ServicePlatformSettlePass
