import FormLang.Architecture.ServicePlatformExit
import FormLang.Architecture.ServicePlatformExitFlags
import FormLang.Architecture.ServicePlatformExitMerge
import FormLang.Architecture.ServicePlatformInvokeDma

/-! Carry the checked rejoin transcript through successful exit gate delivery. -/
namespace FormLang.Architecture.ServicePlatformExitDma
open Backend.X64 Backend.X64ShippedAccept Hardware
open BootByteWalk (Bytes)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformDma (Schedule Batch roots requests merge)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores

open ServicePlatformExitRun (event finish)
open ServicePlatformExitGate (Delivered)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (fuel : Nat) : Option (XSt × ServicePlatformIntRun.Event × List ServiceDma.Reply) := do
  let (out,(op,n,b),rs) ← ServicePlatformRejoinDma.execute ram scratch gf s last t
  let (u,a) ← finish out op n b gf fuel
  return (u,a,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m y' a',
      let a := event out.user (publish y) (afterStores m) gf
      ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
      Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
      (∀ f, execute ram scratch gf s last t f = if f = 60 then some (publish y,a,dev.2) else none) ∧
      ServicePlatformExitRun.execute ram scratch gf (roots s) t 60 = some (publish y',a') ∧
      a.ram = merge a'.ram dev.1 := by
  obtain ⟨o,e,w,q,d,v,out,_,_,entry,res,run,_,read,_,same⟩ :=
    ServicePlatformRejoinDma.first h start s last t len
  obtain ⟨z,c,_⟩ := ServicePlatformShim.call res (ServicePlatformShimPages.device h start entry res)
  obtain ⟨y,m,r⟩ := ServicePlatformInvoke.complete c (ServicePlatformInvokeText.device h start entry c)
  obtain ⟨del,hit⟩ := ServicePlatformExitGate.complete h start c r entry.restore (ts := roots s)
    (fun _ hj => ServicePlatformDma.inside _ _ _ hj)
  obtain ⟨_,_,_,_,_,v',out',_,y',m',_,c',r',del',inst,quiet⟩ :=
    ServicePlatformExit.first h start (roots s) t ((ServicePlatformDma.roots_length s).trans len)
  refine ⟨o,e,w,q,d,v,out,z,y,m,y',event out'.user (publish y') (afterStores m') gf,
    entry,c,r,del,?_,?_,?_⟩
  · intro f
    simp only [execute,run,Option.bind_eq_bind,Option.bind_some,ServicePlatformExit.fuel c r hit f]
    split <;> rfl
  · exact quiet 60
  · have call : memory v = merge (memory v') (ServiceDma.run (requests last s) ram).1 := by
      rw [inst] at read
      obtain ⟨_,_,eq⟩ := Prod.mk.inj (Option.some.inj read) |>.imp_right Prod.mk.inj
      unfold memory
      rw [same,← eq,ServicePlatformShimMerge.post]
    exact ServicePlatformExitMerge.merge del.live del'.live (ServicePlatformExitFlags.agree c r c' r')
      (ServicePlatformInvokeDma.compare r r' call).2 gf

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) (f : Nat) :
    (execute ram scratch gf s last t f).isSome ↔ s.length = k+49 ∧ f = 60 := by
  by_cases len : s.length = k+49
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := first h start s last t len
    rw [run f,and_iff_right len]
    by_cases good : f = 60 <;> simp [good]
  · have fail := mt (ServicePlatformRejoinDma.exact_length h start s last t).mp len
    cases eq : ServicePlatformRejoinDma.execute ram scratch gf s last t with
    | none => simp [execute,eq,len]
    | some => exact False.elim (fail (by rw [eq]; rfl))

#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformExitDma
