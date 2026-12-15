import FormLang.Architecture.ServicePlatformSettlePass
import FormLang.Architecture.ServicePlatformSettleDecision
import FormLang.Architecture.ServicePlatformSettleRetire
import FormLang.Architecture.ServicePlatformSettleChecks
import FormLang.Architecture.ServicePlatformSettleAccount
import FormLang.Architecture.ServicePlatformSettleReload

/-! Both quota decisions on the actual CPU. The second CALL uses the
    post-finish state after checking its bit and all three row fields. -/
namespace FormLang.Architecture.ServicePlatformSettlePair
open Backend.X64 BootByteWalk ServicePlatformSettleABI
open ServicePlatformSettleDecision ServicePlatformSettleStep ServicePlatformSettleChecks
open ServicePlatformInitReset (ledger)
open ServicePlatformSettleStart (AtRet)
open ServicePlatformSettleOuter (restored result)
open ServicePlatformSettleRun (trans caller)
open Sys.KBootQuota (Held Same)
open BootSerialReturn (S)

variable {initial ram m : Bytes} {x z u v : XSt} {t : S} {i : Bool} {f g : Nat}

structure Pair (m : Bytes) (x : XSt) (t : S) (i : Bool) (z u v : XSt)
    (n : Sys.KAdmission.Mem) (f g : Nat) : Prop where
  start : AtRet m i x
  first : ServicePlatformSettlePass.First m i x z t
  finish : Returned i .finish (finishPC i) z u (Sys.KBootQuota.select (ledger x) i) n 1 f
  done : Held n i 1 true
  stale : Returned i .reserve (stalePC i) (checked i u) v n n 0 g
  peer : Same (!i) (ledger x) n

variable {n : Sys.KAdmission.Mem}

theorem pair (h : ServicePlatform.Handoff initial ram) (a : AtRet m i x) (txt : Text ram x)
    (t : S) (r : Sys.KAdmission.Mem) : ∃ z u v n f g, Pair m x t i z u v n f g ∧
      Sys.KBootQuota.Call r i .finish (Sys.KBootQuota.select (ledger x) i) n 1 ∧
      Sys.KBootQuota.Call r i .reserve n n 0 := by
  obtain ⟨n,ok,paid,deny,same,_⟩ := ServicePlatformSettleRetire.calls r a.paid (by
    intro j lt
    unfold ledger
    rw [Nat.mul_add]
    exact a.clear j lt)
  obtain ⟨z,start⟩ := ServicePlatformSettlePass.first a t
  have here := text txt start.frame
  obtain ⟨u,f,finish⟩ := decision h here start.state ok (by decide) (finishPC i)
  have keep : Frame i u (checked i u) := fun _ _ _ => rfl
  have next := text (text here finish.frame) keep
  obtain ⟨v,g,stale⟩ := decision h next (ready finish.state) deny (by decide) (stalePC i)
  exact ⟨z,u,v,n,f,g,⟨a,start,finish,paid,stale,same⟩,ok,deny⟩

variable (a : Pair m x t i z u v n f g)
include a

theorem Pair.frame : Frame i x v := fun j lo off =>
  (a.stale.frame j lo off).trans ((a.finish.frame j lo off).trans (a.first.frame j lo off))

theorem Pair.outer : v.m.mem (v.r RSP+8) = 0x100307 := by
  have outer := a.start.outer
  rw [a.start.sp] at outer
  rw [a.stale.state.sp,a.frame _ (by cases i <;> decide) (.inr (by omega))]
  exact outer

theorem Pair.holds : Held (ledger (result i v)) i 1 true ∧
    BootQuotaChain.NoReplay (ledger (result i v)) i ∧ Same (!i) (ledger x) (ledger (result i v)) := by
  have final := ServicePlatformSettleAccount.final a.stale.state a.done
  exact ⟨final.1,final.2,ServicePlatformSettleAccount.peer a.stale.state a.frame a.peer⟩

omit a in
private theorem checkCPU (i : Bool) (x : XSt) : (checked i x).r 3 = x.r 3 ∧
    (checked i x).df = x.df ∧ Dispatch.Low.Stable x (checked i x) := by
  let step := fun (y : XSt) (j : Nat) => Dispatch.Low.touch y j
  have advance : ∀ (y : XSt) j, y.r 3 = x.r 3 ∧ y.df = x.df ∧ Dispatch.Low.Stable x y →
      (step y j).r 3 = x.r 3 ∧ (step y j).df = x.df ∧ Dispatch.Low.Stable x (step y j) := by
    intro y j e
    exact ⟨e.1, e.2.1, e.2.2.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have first := advance x (8*(Sys.KBootQuota.addr i+1)) ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  have second := advance _ (8*(Sys.KBootQuota.addr i+2)) first
  have third := advance _ (8*(Sys.KBootQuota.addr i+3)) second
  have test : ∀ y : XSt, y.r 3 = x.r 3 ∧ y.df = x.df ∧ Dispatch.Low.Stable x y →
      (ServicePlatformInitABI.tested y).r 3 = x.r 3 ∧ (ServicePlatformInitABI.tested y).df = x.df ∧
      Dispatch.Low.Stable x (ServicePlatformInitABI.tested y) := by
    intro y e
    exact ⟨e.1,e.2.1,e.2.2.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact test _ third

theorem Pair.cpu : v.r 3 = BootPair.token i ∧ v.df = false ∧ Dispatch.Low.Stable x v := by
  obtain ⟨r,d,mid⟩ := checkCPU i u
  exact ⟨(a.stale.job.trans r).trans (a.finish.job.trans a.first.job),
    (a.stale.df.trans d).trans (a.finish.df.trans a.first.df),
    a.first.stable.trans (a.finish.stable.trans (mid.trans a.stale.stable))⟩

def cost (i : Bool) (f g : Nat) :=
  ServicePlatformSettlePass.price i + (f+1) + (8+4) + (g+1) + (if i then 4 else 5) + 3

omit a in
private theorem appendReload {lsr j b} {s : S} (txt : ServicePlatformYieldText.Text b) (t : S)
    (y : XSt) (p : ServicePlatformSettleRun.run lsr b j s = some (atPC t y 0x100307)) :
    ServicePlatformSettleRun.run lsr b (j+3) s = some (atPC t (ServicePlatformSettleReload.args y) 0x100310) :=
  @ServicePlatformSettleRun.trans lsr b j 3 s (atPC t y 0x100307)
    (atPC t (ServicePlatformSettleReload.args y) 0x100310) p (ServicePlatformSettleReload.reload txt lsr t y)

theorem Pair.run (lsr : Nat → Nat) :
    ServicePlatformSettleRun.run lsr m (cost i f g) (atPC t x 0x100521) =
      some (atPC t (ServicePlatformSettleReload.args (result i v)) 0x100310) ∧
    Guest.RetAccess.destination (restored i v) = some 0x100307 := by
  have first := caller lsr a.first.path
  have left := a.finish.run lsr m t
  have leftPC : 0xff000 + Sys.KBootQuota.offset i .finish = finishTarget i := by cases i <;> decide
  rw [leftPC] at left
  have check := checks a.start.text a.finish.state a.done a.finish.flag t
  have again := ServicePlatformSettleCalls.stale a.start.text i t (checked i u)
  have mid := caller lsr (check.trans again)
  have right := a.stale.run lsr m t
  have rightPC : 0xff000 + Sys.KBootQuota.offset i .reserve = ServicePlatformInitCode.reserveTarget i :=
    by cases i <;> decide
  rw [rightPC] at right
  obtain ⟨last,ret⟩ := ServicePlatformSettleOuter.leave a.start.text a.stale.state a.stale.flag a.outer t
  have path := trans (trans (trans first left) mid) right
  have post := caller lsr last
  refine ⟨?_,ret⟩
  unfold cost
  exact appendReload a.start.text t (result i v) (trans path post)

#print axioms pair
#print axioms Pair.frame
#print axioms Pair.outer
#print axioms Pair.holds
#print axioms Pair.cpu
#print axioms Pair.run
end FormLang.Architecture.ServicePlatformSettlePair
