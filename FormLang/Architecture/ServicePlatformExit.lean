import FormLang.Architecture.ServicePlatformExitTail

/-! Consume the first instruction obtained on rejoin exactly once. The same
launch witnesses account for both user execution and the delivered gate.
The gate semantics assume successful hardware delivery. -/
namespace FormLang.Architecture.ServicePlatformExit
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformExitRun
open ServicePlatformRejoinPaid renaming post → afterFetch
open ServicePlatformExitGate (Delivered)

variable {initial ram b m : Bytes} {x w v z y : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr}
  {o q out : ServicePlatformFirstResume.Output} {e d : ServicePlatformIntRun.Event}
  {ts : List Tenant} {t : Tenant}

theorem fuel {a : ServicePlatformIntRun.Event}
    (c : Called ram x scratch gf retire p o e w q d v out z) (r : Pending p x v z y m)
    (hit : finish out (.load 7 0) 4 (afterFetch (byte v)) gf 60 = some (publish y,a)) (f : Nat) :
    finish out (.load 7 0) 4 (afterFetch (byte v)) gf f =
      if f = 60 then some (publish y,a) else none := by
  split
  · next h => exact h.symm ▸ hit
  · next h =>
    have call : ServicePlatformShimStep.finish out (.load 7 0) 4 (afterFetch (byte v)) =
        some (z,memory v) := c.trace.finish_eq
    have fail : ServicePlatformInvoke.finish f z (memory v) = none := by
      cases eq : ServicePlatformInvoke.finish f z (memory v) with
      | none => rfl
      | some => exact False.elim (h ((r.fuel f).mp (by rw [eq]; rfl)))
    simp only [finish,call,Option.bind_eq_bind,Option.bind_some,fail,Option.bind_none]

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m,
      let a := event out.user (publish y) (afterStores m) gf
      ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
      Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
      ServicePlatformRejoin.instruction ram scratch gf ts t = some (.load 7 0,4,afterFetch (byte v)) ∧
      ∀ f, execute ram scratch gf ts t f = if f = 60 then some (publish y,a) else none := by
  obtain ⟨o,e,w,q,d,v,out,entry,_,res,done,inst⟩ := ServicePlatformRejoin.first h start ts t len
  obtain ⟨z,c,_⟩ := ServicePlatformShim.call res (ServicePlatformShimPages.quiet h start entry res)
  obtain ⟨y,m,r⟩ := ServicePlatformInvoke.complete c (ServicePlatformInvokeText.quiet h start entry c)
  obtain ⟨del,hit⟩ := ServicePlatformExitGate.complete h start c r entry.2.1 (ts := ts) (fun _ _ => rfl)
  refine ⟨o,e,w,q,d,v,out,z,y,m,entry,c,r,del,inst,?_⟩
  intro f
  simp only [execute,done,Option.bind_eq_bind,Option.bind_some,res.fetch]
  exact fuel c r hit f

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) (f : Nat) :
    (execute ram scratch gf ts t f).isSome ↔ ts.length = k+49 ∧ f = 60 := by
  by_cases len : ts.length = k+49
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run⟩ := first h start ts t len
    rw [run f,and_iff_right len]
    by_cases good : f = 60 <;> simp [good]
  · have fail := mt (ServicePlatformRejoin.exact_length h start ts t).mp len
    cases eq : ServicePlatformRejoin.execute ram scratch gf ts t with
    | none => simp [execute,eq,len]
    | some out =>
      cases read : ServicePlatformRejoinFetch.fetch out with
      | none => simp [execute,eq,read,len]
      | some => exact False.elim (fail (by rw [ServicePlatformRejoin.instruction,eq,Option.bind_some,read]; rfl))

#print axioms fuel
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformExit
